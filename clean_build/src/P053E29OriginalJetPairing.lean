import P053OriginalRegularNativeLift
import KnotHolonomy.P002I02.OriginalActualQuotients

/-! Original finite-jet pairing descent requires actual lifting of equal
base points. The unrelated positive-orientation fields are not used. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000
open Set
open scoped Topology ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P036OriginalJetPairing
open NativeFiniteJets
universe u v
variable {M : Type u} [TopologicalSpace M] [T2Space M]
variable [MeasurableSpace M] [BorelSpace M]
variable {A : NativeAtlasData M}

/-- Exactly the non-orientation lifting field used by scalar descent. -/
def LiftComplete (A : NativeAtlasData M) : Prop :=
  ∀ (i j : A.Chart) (x y : A.Model),
    x ∈ A.domain i → y ∈ A.domain j → A.projection i x = A.projection j y →
      ∃ a : A.Arrow, A.sourceChart a = i ∧ A.targetChart a = j ∧
        x ∈ A.arrowDomain a ∧ A.arrow a x = y

/-- Same global scalar, same measure, same compact support; the proof uses
only actual lifting of equal projected points. -/
theorem scalar_descent_integrable (hLift : LiftComplete A)
    (F : A.Chart → A.Model → ℝ)
    (hF : ∀ a x, x ∈ A.arrowDomain a →
      F (A.targetChart a) (A.arrow a x) = F (A.sourceChart a) x)
    (hcont : ∀ i, ContinuousOn (F i) (A.domain i))
    (K : Set M) (hK : IsCompact K)
    (hzero : ∀ i x, x ∈ A.domain i → A.projection i x ∉ K → F i x = 0)
    (μ : MeasureTheory.Measure M) [MeasureTheory.IsFiniteMeasureOnCompacts μ] :
    ∃ f : M → ℝ, Continuous f ∧ HasCompactSupport f ∧
      MeasureTheory.Integrable f μ ∧
      ∀ i x, x ∈ A.domain i → f (A.projection i x) = F i x := by
  let h := fun p => A.covers p
  let f : M → ℝ := fun p => F (h p).choose (h p).choose_spec.choose
  have read : ∀ i x, x ∈ A.domain i → f (A.projection i x) = F i x := by
    intro i x hx
    let p := A.projection i x
    let j := (h p).choose
    let y := (h p).choose_spec.choose
    have hy : y ∈ A.domain j := (h p).choose_spec.choose_spec.1
    have hp : A.projection i x = A.projection j y :=
      (h p).choose_spec.choose_spec.2.symm
    obtain ⟨a,hi,hj,ha,hy'⟩ := hLift i j x y hx hy hp
    have he := hF a x ha
    rw [hi, hj, hy'] at he
    exact he
  have hf : Continuous f :=
    NativePositiveWeights.continuous_of_chartwise (fun i =>
      (hcont i).congr (fun x hx => read i x hx))
  have hc : HasCompactSupport f := by
    apply hK.of_isClosed_subset isClosed_closure
    apply closure_minimal _ hK.isClosed
    intro p hp
    by_contra hnot
    obtain ⟨i,x,hx,hp'⟩ := A.covers p
    subst p
    exact hp ((read i x hx).trans (hzero i x hx hnot))
  exact ⟨f,hf,hc,hf.integrable_of_hasCompactSupport hc,read⟩

variable {V : A.Chart → Type v} [∀ i, NormedAddCommGroup (V i)]
variable [∀ i, InnerProductSpace ℝ (V i)]
variable {B : NativeAdjointData A V} {q : ℕ}
variable {R : NativeOrderedTensorData A V B q}
variable (C : LocalConnectionCoefficients A V) (g : NativeMetricData A)
variable (hA : ∀ i, ContDiffOn ℝ ∞ (C.coefficient i) (A.domain i))
variable (hΓ : ∀ i, ContDiffOn ℝ ∞ (C.christoffel i) (A.domain i))
variable (hCov : ActualFirstCovariantArrowLaw B C)
local notation "Core" => NativeCompactCore.Core A
  (fun i => NativeOrdered A.dimension q (V i)) R.toNativeLinearTransport

include hA hΓ hCov in
/-- The original all-jet integrand and integral exist without changing the
connection, metric, compact core, derivative order, or original measure. -/
theorem nativeAllJetPairing_of_lift (hLift : LiftComplete A)
    (m : ℕ) (μ : MeasureTheory.Measure M) [MeasureTheory.IsFiniteMeasureOnCompacts μ]
    (s t : Core) :
    ∃ f : M → ℝ, Continuous f ∧ HasCompactSupport f ∧
      MeasureTheory.Integrable f μ ∧
      ∀ i x, x ∈ A.domain i → f (A.projection i x) = nativeJetPairing C g s t m i x := by
  obtain ⟨K,hK,hzero⟩ := orderedCovariantTensorJet_common_compactSupport C s hA hΓ
  apply scalar_descent_integrable hLift (nativeJetPairing C g s t m)
    (nativeJetPairing_all_orders_arrow B C hA hΓ hCov g s t m)
    (fun i => (nativeJetPairing_smooth C g s t hA hΓ m i).continuousOn) K hK _ μ
  intro i x hx hk
  unfold nativeJetPairing
  apply Finset.sum_eq_zero
  intro n hn
  rw [hzero n i x hx hk]
  simp [nativeOrderedPairing]

/-- The same literal original jet pairing selected from its proved descent. -/
def field (hLift : LiftComplete A)
    (m : ℕ) (μ : MeasureTheory.Measure M) [MeasureTheory.IsFiniteMeasureOnCompacts μ]
    (s t : Core) : M → ℝ :=
  Classical.choose (nativeAllJetPairing_of_lift C g hA hΓ hCov hLift m μ s t)

theorem field_spec (hLift : LiftComplete A)
    (m : ℕ) (μ : MeasureTheory.Measure M) [MeasureTheory.IsFiniteMeasureOnCompacts μ]
    (s t : Core) :
    Continuous (field C g hA hΓ hCov hLift m μ s t) ∧
      HasCompactSupport (field C g hA hΓ hCov hLift m μ s t) ∧
      MeasureTheory.Integrable (field C g hA hΓ hCov hLift m μ s t) μ ∧
      ∀ i x, x ∈ A.domain i →
        field C g hA hΓ hCov hLift m μ s t (A.projection i x) =
          nativeJetPairing C g s t m i x :=
  Classical.choose_spec (nativeAllJetPairing_of_lift C g hA hΓ hCov hLift m μ s t)

/-- Kernel proof irrelevance gives literal equality with the original
implementation whenever its older, larger parameter is available. -/
theorem field_eq_original (hLift : LiftComplete A) (L : NativeAtlasLaws A)
    (m : ℕ) (μ : MeasureTheory.Measure M) [MeasureTheory.IsFiniteMeasureOnCompacts μ]
    (s t : Core) :
    field C g hA hΓ hCov hLift m μ s t =
      globalJetPairingField L C g hA hΓ hCov m μ s t := by
  rfl

#print axioms scalar_descent_integrable
#print axioms nativeAllJetPairing_of_lift
#print axioms field_eq_original
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P036OriginalJetPairing
