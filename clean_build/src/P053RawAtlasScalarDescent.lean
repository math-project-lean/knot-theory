import KnotHolonomy.ContractRevision20261117.SourceForward0306.Analytic.I02ActualEnergyDescent
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Analytic.I02NativeGlobalFiniteJetForm
import P037DiffeomorphicNativeAtlas

/-! The I02 finite-jet pairing on an unoriented raw atlas. Scalar descent
uses only completeness of the actual overlap arrows; no orientation law or
compact global partition is needed. Compact support comes from the original
compact smooth core, as in I02. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 1200000
open Set Function MeasureTheory
open scoped ContDiff Topology BigOperators InnerProductSpace Manifold
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open NativeFiniteJets

namespace P053.RawAtlasScalarDescent
universe u v w r
variable {M : Type u} [TopologicalSpace M]

/-- The exact overlap completeness field used by scalar descent. -/
def LiftComplete (A : NativeAtlasData M) : Prop :=
  ∀ i j z w, z ∈ A.domain i → w ∈ A.domain j → A.projection i z = A.projection j w →
    ∃ a : A.Arrow, A.sourceChart a = i ∧ A.targetChart a = j ∧
      z ∈ A.arrowDomain a ∧ A.arrow a z = w

theorem liftComplete_of_nativeLaws {A : NativeAtlasData M} (L : NativeAtlasLaws A) :
    LiftComplete A := L.lift_complete

theorem liftComplete_of_diffeomorphicCover
    {E : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type w} [TopologicalSpace H] [ChartedSpace H M]
    (I : ModelWithCorners ℝ E H) {m : ℕ} {ι : Type u}
    (C : ι → PartialDiffeomorph I 𝓘(ℝ,NativeE m) M (NativeE m) ∞)
    (covers : ∀ p : M, ∃ i : ι, p ∈ (C i).source) :
    LiftComplete (P037NativeAtlas.ofDiffeomorphicCover I C covers) := by
  intro i j z w hz hw same
  obtain ⟨hmem,hmap⟩ := P037NativeAtlas.overlap_covers_same_native_point I C covers i j z w hz hw same
  exact ⟨(i,j),rfl,rfl,hmem,hmap⟩

variable [T2Space M] [MeasurableSpace M] [BorelSpace M] {A : NativeAtlasData M}
  (L : LiftComplete A)

include L in
theorem globalScalar_descent_integrable
    (F : A.Chart → A.Model → ℝ)
    (hF : ∀ t x, x ∈ A.arrowDomain t →
      F (A.targetChart t) (A.arrow t x) = F (A.sourceChart t) x)
    (hcont : ∀ i, ContinuousOn (F i) (A.domain i))
    (K : Set M) (hK : IsCompact K)
    (hzero : ∀ i x, x ∈ A.domain i → A.projection i x ∉ K → F i x = 0)
    (μ : Measure M) [IsFiniteMeasureOnCompacts μ] :
    ∃ f : M → ℝ, Continuous f ∧ HasCompactSupport f ∧ Integrable f μ ∧
      ∀ i x, x ∈ A.domain i → f (A.projection i x) = F i x := by
  classical
  let h (p : M) := A.covers p
  let f (p : M) := F (h p).choose (h p).choose_spec.choose
  have read (i : A.Chart) (x : A.Model) (hx : x ∈ A.domain i) : f (A.projection i x) = F i x := by
    let p := A.projection i x
    let j := (h p).choose
    let y := (h p).choose_spec.choose
    have hy : y ∈ A.domain j := (h p).choose_spec.choose_spec.1
    have eq : A.projection i x = A.projection j y := (h p).choose_spec.choose_spec.2.symm
    obtain ⟨t,hi,hj,ht,hy'⟩ := L i j x y hx hy eq
    have e := hF t x ht
    rw [hi,hj,hy'] at e
    exact e
  have hf : Continuous f := NativePositiveWeights.continuous_of_chartwise (A := A) (fun i =>
    (hcont i).congr (fun x hx => read i x hx))
  have hc : HasCompactSupport f := by
    apply hK.of_isClosed_subset isClosed_closure
    apply closure_minimal _ hK.isClosed
    intro p hp
    by_contra hnot
    obtain ⟨i,x,hx,rfl⟩ := A.covers p
    exact hp ((read i x hx).trans (hzero i x hx hnot))
  exact ⟨f,hf,hc,hf.integrable_of_hasCompactSupport hc,read⟩

variable {V : A.Chart → Type r} [∀ i, NormedAddCommGroup (V i)]
  [∀ i, InnerProductSpace ℝ (V i)] {B : NativeAdjointData A V}
  {q : ℕ} {R : NativeOrderedTensorData A V B q}
  (C : LocalConnectionCoefficients A V) (g : NativeMetricData A)
  (hA : ∀ i, ContDiffOn ℝ ∞ (C.coefficient i) (A.domain i))
  (hΓ : ∀ i, ContDiffOn ℝ ∞ (C.christoffel i) (A.domain i))
  (hCov : ActualFirstCovariantArrowLaw B C)
  (m : ℕ) (μ : Measure M) [IsFiniteMeasureOnCompacts μ]
local notation "K" => NativeCompactCore.Core A (fun i => NativeOrdered A.dimension q (V i)) R.toNativeLinearTransport

include L hA hΓ hCov in
theorem nativeAllJetPairing_on_same_measure (s t : K) :
    ∃ f : M → ℝ, Continuous f ∧ HasCompactSupport f ∧ Integrable f μ ∧
      ∀ i x, x ∈ A.domain i → f (A.projection i x) = nativeJetPairing C g s t m i x := by
  obtain ⟨supportSet,hK,hzero⟩ := orderedCovariantTensorJet_common_compactSupport C s hA hΓ
  refine globalScalar_descent_integrable L (nativeJetPairing C g s t m)
    (nativeJetPairing_all_orders_arrow B C hA hΓ hCov g s t m)
    (fun i => (nativeJetPairing_smooth C g s t hA hΓ m i).continuousOn) supportSet hK ?_ μ
  intro i x hx hk
  unfold nativeJetPairing
  apply Finset.sum_eq_zero
  intro n _
  rw [hzero n i x hx hk]
  simp [nativeOrderedPairing]

def globalJetPairingField (s t : K) : M → ℝ :=
  Classical.choose (nativeAllJetPairing_on_same_measure L C g hA hΓ hCov m μ s t)

local notation "F" => globalJetPairingField L C g hA hΓ hCov m μ

theorem globalJetPairingField_spec (s t : K) :
    Continuous (F s t) ∧ HasCompactSupport (F s t) ∧ Integrable (F s t) μ ∧
      ∀ i x, x ∈ A.domain i → F s t (A.projection i x) = nativeJetPairing C g s t m i x :=
  Classical.choose_spec (nativeAllJetPairing_on_same_measure L C g hA hΓ hCov m μ s t)

theorem globalJetPairingField_read (s t : K) (i : A.Chart) (x : A.Model) (hx : x ∈ A.domain i) :
    F s t (A.projection i x) = nativeJetPairing C g s t m i x :=
  (globalJetPairingField_spec L C g hA hΓ hCov m μ s t).2.2.2 i x hx

local notation "read" => globalJetPairingField_read L C g hA hΓ hCov m μ

theorem globalJetPairingField_unique (s t : K) (a : M → ℝ)
    (ha : ∀ i x, x ∈ A.domain i → a (A.projection i x) = nativeJetPairing C g s t m i x) :
    a = F s t := by
  funext p
  obtain ⟨i,x,hx,rfl⟩ := A.covers p
  exact (ha i x hx).trans (read s t i x hx).symm

theorem globalJetPairingField_add (s t u : K) : F (s+t) u = F s u + F t u := by
  funext p
  obtain ⟨i,x,hx,rfl⟩ := A.covers p
  simp only [Pi.add_apply, read _ _ i x hx]
  exact nativeJetPairing_add_left C g s t u hA hΓ m i x hx

theorem globalJetPairingField_smul (c : ℝ) (s t : K) :
    F (c • s) t = fun p => c * F s t p := by
  funext p
  obtain ⟨i,x,hx,rfl⟩ := A.covers p
  simp only [read _ _ i x hx]
  exact nativeJetPairing_smul_left C g s t hA hΓ c m i x hx

theorem globalJetPairingField_comm (s t : K) : F s t = F t s := by
  funext p
  obtain ⟨i,x,hx,rfl⟩ := A.covers p
  rw [read s t i x hx,read t s i x hx]
  unfold nativeJetPairing
  apply Finset.sum_congr rfl
  intro n _
  exact nativeOrderedPairing_comm g i x hx _ _

theorem globalJetPairingField_nonneg (s : K) (p : M) : 0 ≤ F s s p := by
  obtain ⟨i,x,hx,rfl⟩ := A.covers p
  rw [read s s i x hx]
  unfold nativeJetPairing
  apply Finset.sum_nonneg
  intro n _
  rw [← nativeOrderedEnergy_eq_intrinsic g i x hx]
  exact orderedCoefficientEnergy_nonneg _ _

/-- The I02 form with the same actual native core, measure, metric and all
covariant slots. The weaker atlas input omits only unused orientation laws. -/
def globalFiniteJetPreInner : PreInnerProductSpace.Core ℝ K where
  inner s t := ∫ p, F s t p ∂μ
  conj_inner_symm s t := by
    change (∫ p,F t s p ∂μ) = ∫ p,F s t p ∂μ
    rw [globalJetPairingField_comm L C g hA hΓ hCov m μ t s]
  re_inner_nonneg s := by
    change 0 ≤ ∫ p,F s s p ∂μ
    exact integral_nonneg (globalJetPairingField_nonneg L C g hA hΓ hCov m μ s)
  add_left s t u := by
    change (∫ p,F (s+t) u p ∂μ) = (∫ p,F s u p ∂μ) + ∫ p,F t u p ∂μ
    rw [globalJetPairingField_add L C g hA hΓ hCov m μ s t u]
    exact integral_add (globalJetPairingField_spec L C g hA hΓ hCov m μ s u).2.2.1
      (globalJetPairingField_spec L C g hA hΓ hCov m μ t u).2.2.1
  smul_left s t c := by
    change (∫ p,F (c • s) t p ∂μ) = c * ∫ p,F s t p ∂μ
    rw [globalJetPairingField_smul L C g hA hΓ hCov m μ c s t,integral_const_mul]

/-- Where the original oriented atlas laws are available, this is literally
the same I02 finite-jet form, independently of the choice in scalar descent. -/
theorem globalFiniteJetPreInner_inner_eq_original (AL : NativeAtlasLaws A) (s t : K) :
    (globalFiniteJetPreInner (R := R) L C g hA hΓ hCov m μ).inner s t =
      (NativeFiniteJets.globalFiniteJetPreInner (R := R) AL C g hA hΓ hCov m μ).inner s t := by
  change (∫ p, F s t p ∂μ) =
    ∫ p, NativeFiniteJets.globalJetPairingField AL C g hA hΓ hCov m μ s t p ∂μ
  apply integral_congr_ae
  filter_upwards [] with p
  obtain ⟨i,x,hx,rfl⟩ := A.covers p
  exact (read s t i x hx).trans
    (NativeFiniteJets.globalJetPairingField_read AL C g hA hΓ hCov m μ s t i x hx).symm

#print axioms globalScalar_descent_integrable
#print axioms globalFiniteJetPreInner
#print axioms globalFiniteJetPreInner_inner_eq_original
end P053.RawAtlasScalarDescent
