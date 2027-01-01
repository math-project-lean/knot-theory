import CutoffMultipliers
import GeometryLocalizedCompletion
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
open Set Function Filter MeasureTheory
open scoped Topology BigOperators ContDiff ENNReal
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open NativeEuclideanL2 NativeCompactMultipliers NativeWeakJetFaithfulness
open P038.FourierCompletedMatrix P038.NegativeMatrixMultiplier P038.Cutoffs
namespace P038.ChartMatrixTransport
universe u v w
variable {M : Type u} [TopologicalSpace M] [T2Space M] {A : NativeAtlasData M}
  {i : A.Chart} {K : Set A.Model} {r t m : ℕ}

/-- Actual coefficient field multiplied by the produced outer cutoff. -/
def matrix (c : NativeCutoff A i K) (R : A.Model → NativeE r →L[ℝ] NativeE t)
    (x : A.Model) : NativeE r →L[ℝ] NativeE t := c.value x • R x

theorem matrix_support (c : NativeCutoff A i K)
    (R : A.Model → NativeE r →L[ℝ] NativeE t) : tsupport (matrix c R) ⊆ c.carrier := by
  apply closure_minimal _ c.compact_carrier.isClosed
  intro x hx
  by_contra hn
  apply hx
  change c.value x • R x = 0
  rw [cutoff_zero_of_out c.support_subset hn]
  exact zero_smul ℝ (R x)

theorem matrix_smooth (c : NativeCutoff A i K)
    (R : A.Model → NativeE r →L[ℝ] NativeE t)
    (hR : ContDiffOn ℝ ∞ R (A.domain i)) : ContDiff ℝ ∞ (matrix c R) := by
  apply NativeCompactTestStages.contDiff_of_compact_inside
    (A.domain_open i) c.compact_carrier c.carrier_subset
  · exact c.smooth.contDiffOn.smul hR
  · intro x hx
    change c.value x • R x = 0
    rw [cutoff_zero_of_out c.support_subset hx]
    exact zero_smul ℝ (R x)

def multiplier (c : NativeCutoff A i K)
    (R : A.Model → NativeE r →L[ℝ] NativeE t)
    (hR : ContDiffOn ℝ ∞ R (A.domain i)) (m : ℕ) :
    SchwartzGraphCompletion A.dimension r m →L[ℝ] SchwartzGraphCompletion A.dimension t m :=
  completedCompactMatrix (matrix c R) ((matrix_smooth c R hR).of_le (by simp))
    c.carrier c.compact_carrier (matrix_support c R)

def budget (c : NativeCutoff A i K)
    (R : A.Model → NativeE r →L[ℝ] NativeE t)
    (hR : ContDiffOn ℝ ∞ R (A.domain i)) (m : ℕ) : ℝ :=
  completedMatrixConstant A.dimension m
    (coefficientBound (m:=m) (matrix c R) ((matrix_smooth c R hR).of_le (by simp))
      c.carrier c.compact_carrier (matrix_support c R))

theorem budget_nonneg (c : NativeCutoff A i K)
    (R : A.Model → NativeE r →L[ℝ] NativeE t)
    (hR : ContDiffOn ℝ ∞ R (A.domain i)) (m : ℕ) : 0 ≤ budget c R hR m :=
  Real.sqrt_nonneg _

theorem multiplier_bound (c : NativeCutoff A i K)
    (R : A.Model → NativeE r →L[ℝ] NativeE t)
    (hR : ContDiffOn ℝ ∞ R (A.domain i)) (m : ℕ)
    (u : SchwartzGraphCompletion A.dimension r m) :
    ‖multiplier c R hR m u‖ ≤ budget c R hR m * ‖u‖ :=
  productCompletion_bound _ _ _ _ _ u

theorem multiplier_zero_ae (c : NativeCutoff A i K)
    (R : A.Model → NativeE r →L[ℝ] NativeE t)
    (hR : ContDiffOn ℝ ∞ R (A.domain i)) (m : ℕ)
    (u : SchwartzGraphCompletion A.dimension r m) :
    (fun x => completedWeakSlot A.dimension t m (zeroJetIndex A.dimension m)
      (multiplier c R hR m u) x) =ᵐ[volume]
      (fun x => c.value x • R x (completedWeakSlot A.dimension r m (zeroJetIndex A.dimension m) u x)) :=
  completedCompactMatrix_zero_ae _ _ _ _ _ u

/-- Both finite Leibniz maps return exactly the original dense Schwartz
insertion when the actual pointwise inverse holds on the true support. -/
theorem multiplier_core_inverse (c : NativeCutoff A i K)
    (R : A.Model → NativeE r →L[ℝ] NativeE t)
    (S : A.Model → NativeE t →L[ℝ] NativeE r)
    (hR : ContDiffOn ℝ ∞ R (A.domain i)) (hS : ContDiffOn ℝ ∞ S (A.domain i))
    (m : ℕ) (f : SchwartzMap A.Model (NativeE r))
    (hfsupp : ∀ x ∉ K, f x = 0) (hSR : ∀ x ∈ K, S x (R x (f x)) = f x) :
    multiplier c S hS m (multiplier c R hR m
      ((show SchwartzGraphCore A.dimension r m from f) : SchwartzGraphCompletion A.dimension r m)) =
      ((show SchwartzGraphCore A.dimension r m from f) : SchwartzGraphCompletion A.dimension r m) := by
  unfold multiplier
  rw [completedCompactMatrix_smoothCore (matrix c R) (matrix_smooth c R hR) c.carrier c.compact_carrier (matrix_support c R) f,
    completedCompactMatrix_smoothCore (matrix c S) (matrix_smooth c S hS) c.carrier c.compact_carrier (matrix_support c S)]
  apply congrArg (fun f : SchwartzMap A.Model (NativeE r) =>
    ((show SchwartzGraphCore A.dimension r m from f) : SchwartzGraphCompletion A.dimension r m))
  apply SchwartzMap.ext
  intro x
  change (c.value x • S x) ((c.value x • R x) (f x)) = f x
  by_cases hx : x ∈ K
  · simp only [c.one x (c.contains hx),one_smul]
    exact hSR x hx
  · rw [hfsupp x hx]
    simp

section Closure
variable {E : Type v} [AddCommGroup E] [Module ℝ E]
  {H : Type w} [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
  (J : E →ₗ[ℝ] H) (T : E →ₗ[ℝ] SchwartzGraphCompletion A.dimension r m)
  (c : NativeCutoff A i K)
  (R : A.Model → NativeE r →L[ℝ] NativeE t)
  (S : A.Model → NativeE t →L[ℝ] NativeE r)
  (hR : ContDiffOn ℝ ∞ R (A.domain i)) (hS : ContDiffOn ℝ ∞ S (A.domain i))
  (F G : ℝ) (hF : 0 ≤ F) (hG : 0 ≤ G)
  (boundF : ∀ s, ‖T s‖ ≤ F * ‖J s‖) (boundG : ∀ s, ‖J s‖ ≤ G * ‖T s‖)
  (coreInverse : ∀ s, multiplier c S hS m (multiplier c R hR m (T s)) = T s)

def weightedCore : E →ₗ[ℝ] SchwartzGraphCompletion A.dimension t m :=
  (multiplier c R hR m).toLinearMap.comp T

include boundF in
theorem weightedCore_forward (s : E) :
    ‖weightedCore T c R hR s‖ ≤ (budget c R hR m * F) * ‖J s‖ := by
  exact (multiplier_bound c R hR m (T s)).trans
    ((mul_le_mul_of_nonneg_left (boundF s) (budget_nonneg c R hR m)).trans_eq (mul_assoc _ _ _).symm)

include hG boundG coreInverse in
theorem weightedCore_reverse (s : E) :
    ‖J s‖ ≤ (G * budget c S hS m) * ‖weightedCore T c R hR s‖ := by
  calc
    _ ≤ G * ‖T s‖ := boundG s
    _ = G * ‖multiplier c S hS m (weightedCore T c R hR s)‖ := by
      change G * ‖T s‖ = G * ‖multiplier c S hS m (multiplier c R hR m (T s))‖
      rw [coreInverse s]
    _ ≤ G * (budget c S hS m * ‖weightedCore T c R hR s‖) :=
      mul_le_mul_of_nonneg_left (multiplier_bound c S hS m _) hG
    _ = _ := (mul_assoc _ _ _).symm

/-- E15 after the actual smooth half-density/frame matrix change. The range
is precisely the closure of this same native stage's physical coefficient map. -/
def weightedEquivalence : P038.LocalizedCompletion.closedStage J ≃L[ℝ]
    P038.LocalizedCompletion.closedStage (weightedCore T c R hR) :=
  P038.LocalizedCompletion.equivalence J (weightedCore T c R hR)
    (budget c R hR m * F) (G * budget c S hS m)
    (weightedCore_forward J T c R hR F boundF)
    (weightedCore_reverse J T c R S hR hS G hG boundG coreInverse)

end Closure
end P038.ChartMatrixTransport
