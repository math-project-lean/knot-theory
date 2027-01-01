import KnotHolonomy.ContractRevision20261117.SourceForward0306.Analytic.I02ActualEnergyDescent
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 80000
set_option backward.isDefEq.respectTransparency false
open Set MeasureTheory
open scoped Topology ContDiff BigOperators InnerProductSpace
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.NativeFiniteJets
universe u v
variable {M : Type u} [TopologicalSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]
  {A : NativeAtlasData M} (L : NativeAtlasLaws A)
variable {V : A.Chart → Type v} [∀ i, NormedAddCommGroup (V i)]
  [∀ i, InnerProductSpace ℝ (V i)] {B : NativeAdjointData A V}
variable {q : ℕ} {R : NativeOrderedTensorData A V B q}
variable (C : LocalConnectionCoefficients A V) (g : NativeMetricData A)
variable (hA : ∀ i, ContDiffOn ℝ ∞ (C.coefficient i) (A.domain i))
variable (hΓ : ∀ i, ContDiffOn ℝ ∞ (C.christoffel i) (A.domain i))
variable (hCov : ActualFirstCovariantArrowLaw B C)
variable (m : ℕ) (μ : Measure M) [IsFiniteMeasureOnCompacts μ]
local notation "K" => NativeCompactCore.Core A (fun i => NativeOrdered A.dimension q (V i)) R.toNativeLinearTransport

/-- The actual I01 core pairing descended to the same physical carrier.
Its unique readback on every lift is proved separately. -/
def globalJetPairingField (s t : K) : M → ℝ :=
  Classical.choose (nativeAllJetPairing_on_same_measure L B C g s t hA hΓ hCov m μ)

local notation "F" => globalJetPairingField L C g hA hΓ hCov m μ

theorem globalJetPairingField_spec (s t : K) :
    Continuous (F s t) ∧ HasCompactSupport (F s t) ∧ Integrable (F s t) μ ∧
      ∀ i x, x ∈ A.domain i → F s t (A.projection i x) = nativeJetPairing C g s t m i x :=
  Classical.choose_spec (nativeAllJetPairing_on_same_measure L B C g s t hA hΓ hCov m μ)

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

theorem globalJetPairingField_add (s t u : K) :
    F (s+t) u = F s u + F t u := by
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

theorem globalJetPairingField_comm (s t : K) :
    F s t = F t s := by
  funext p
  obtain ⟨i,x,hx,rfl⟩ := A.covers p
  rw [read s t i x hx,read t s i x hx]
  unfold nativeJetPairing
  apply Finset.sum_congr rfl
  intro n _
  exact nativeOrderedPairing_comm g i x hx _ _

theorem globalJetPairingField_nonneg (s : K) (p : M) :
    0 ≤ F s s p := by
  obtain ⟨i,x,hx,rfl⟩ := A.covers p
  rw [read s s i x hx]
  unfold nativeJetPairing
  apply Finset.sum_nonneg
  intro n _
  rw [← nativeOrderedEnergy_eq_intrinsic g i x hx]
  exact orderedCoefficientEnergy_nonneg _ _

/-- Actual same-measure sum of all finite covariant orders. No local density
comparison, presumed isometry or abstract norm property is a field. -/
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

#print axioms globalJetPairingField_unique
#print axioms globalFiniteJetPreInner
end KnotHolonomy.ContractRevision20261117.SourceForward0306.NativeFiniteJets
