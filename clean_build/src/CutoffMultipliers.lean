import CutoffsOriginal
import NegativeMatrixMultiplier
import SignedFourier

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
open Function Set Filter MeasureTheory
open scoped Topology BigOperators ContDiff ENNReal SchwartzMap
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open NativeEuclideanL2 NativeWeakJetFaithfulness NativeCompactMultipliers
open P038.FourierCompletedMatrix P038.NegativeFourierDual P038.NegativeMatrixMultiplier
namespace P038.Cutoffs
universe u
variable {M : Type u} [TopologicalSpace M] [T2Space M]
  {A : NativeAtlasData M} {i : A.Chart} {K : Set A.Model}

def NativeCutoff.scalarMatrix (c : NativeCutoff A i K) (r : ℕ) (x : A.Model) :
    NativeE r →L[ℝ] NativeE r := c.value x • ContinuousLinearMap.id ℝ (NativeE r)

theorem NativeCutoff.scalarMatrix_smooth (c : NativeCutoff A i K) (r : ℕ) :
    ContDiff ℝ ∞ (c.scalarMatrix r) := c.smooth.smul contDiff_const

theorem NativeCutoff.scalarMatrix_support (c : NativeCutoff A i K) (r : ℕ) :
    tsupport (c.scalarMatrix r) ⊆ c.carrier := by
  apply closure_minimal _ c.compact_carrier.isClosed
  intro x hx
  by_contra hn
  have h0 := cutoff_zero_of_out c.support_subset hn
  apply hx
  change c.value x • ContinuousLinearMap.id ℝ (NativeE r) = 0
  rw [h0]
  exact zero_smul ℝ (ContinuousLinearMap.id ℝ (NativeE r))

theorem NativeCutoff.scalarMatrix_adjoint (c : NativeCutoff A i K) (r : ℕ) :
    adjointField (c.scalarMatrix r) = c.scalarMatrix r := by
  funext x
  simp only [adjointField,NativeCutoff.scalarMatrix,map_smul,ContinuousLinearMap.adjoint_id]

/-- Positive E16 uses the new E12 completion theorem, with its exact original
finite-order graph target and its explicit finite derivative budget. -/
def NativeCutoff.positiveMultiplier (c : NativeCutoff A i K) (r m : ℕ) :
    SchwartzGraphCompletion A.dimension r m →L[ℝ] SchwartzGraphCompletion A.dimension r m :=
  completedCompactMatrix (c.scalarMatrix r) ((c.scalarMatrix_smooth r).of_le (by simp))
    c.carrier c.compact_carrier (c.scalarMatrix_support r)

def NativeCutoff.positiveBudget (c : NativeCutoff A i K) (r m : ℕ) : ℝ :=
  completedMatrixConstant A.dimension m
    (coefficientBound (m := m) (c.scalarMatrix r) ((c.scalarMatrix_smooth r).of_le (by simp))
      c.carrier c.compact_carrier (c.scalarMatrix_support r))

theorem NativeCutoff.positiveMultiplier_bound (c : NativeCutoff A i K) (r m : ℕ)
    (v : SchwartzGraphCompletion A.dimension r m) :
    ‖c.positiveMultiplier r m v‖ ≤ c.positiveBudget r m * ‖v‖ :=
  productCompletion_bound _ _ _ _ _ v

theorem NativeCutoff.positiveMultiplier_original (c : NativeCutoff A i K) (r m : ℕ)
    (v : SchwartzGraphCompletion A.dimension r m) :
    (fun x : A.Model => completedWeakSlot A.dimension r m (zeroJetIndex A.dimension m)
      (c.positiveMultiplier r m v) x) =ᵐ[volume]
        (fun x => c.value x • completedWeakSlot A.dimension r m (zeroJetIndex A.dimension m) v x) :=
  completedCompactMatrix_zero_ae _ _ _ _ _ v

/-- The negative cutoff is the exact real transpose of the same positive
coefficient map. Since the scalar matrix is self-adjoint, no frame is changed. -/
def NativeCutoff.negativeMultiplier (c : NativeCutoff A i K) (r m : ℕ) :
    Negative A.dimension r m →L[ℝ] Negative A.dimension r m :=
  pullback (c.positiveMultiplier r m)

theorem NativeCutoff.negativeMultiplier_bound (c : NativeCutoff A i K) (r m : ℕ)
    (T : Negative A.dimension r m) :
    ‖c.negativeMultiplier r m T‖ ≤ c.positiveBudget r m * ‖T‖ :=
  (pullback_norm _ T).trans (mul_le_mul_of_nonneg_right
    (completedCompactMatrix_norm _ _ _ _ _) (norm_nonneg _))

def NativeCutoff.cutoffTest (c : NativeCutoff A i K) (r : ℕ)
    (f : SchwartzMap A.Model (NativeE r)) : SchwartzMap A.Model (NativeE r) :=
  smoothProduct (c.scalarMatrix r) (c.scalarMatrix_smooth r) c.carrier
    c.compact_carrier (c.scalarMatrix_support r) f

@[simp] theorem NativeCutoff.cutoffTest_apply (c : NativeCutoff A i K) (r : ℕ)
    (f : SchwartzMap A.Model (NativeE r)) (x : A.Model) :
    c.cutoffTest r f x = c.value x • f x := rfl

theorem NativeCutoff.negativeMultiplier_original (c : NativeCutoff A i K) (r m : ℕ)
    (T : Negative A.dimension r m) (f : SchwartzMap A.Model (NativeE r)) :
    c.negativeMultiplier r m T
      ((show SchwartzGraphCore A.dimension r m from f) : SchwartzGraphCompletion A.dimension r m) =
      T ((show SchwartzGraphCore A.dimension r m from c.cutoffTest r f) :
        SchwartzGraphCompletion A.dimension r m) := by
  change T (c.positiveMultiplier r m
      ((show SchwartzGraphCore A.dimension r m from f) : SchwartzGraphCompletion A.dimension r m)) = _
  congr 1
  exact completedCompactMatrix_smoothCore _ _ _ _ _ f

/-- Every signed order retains its original positive or dual carrier. -/
def NativeCutoff.signedMultiplier (c : NativeCutoff A i K) (r : ℕ) (s : ℤ) :
    SignedFourier.Chart A.dimension r s →L[ℝ] SignedFourier.Chart A.dimension r s := by
  cases s with
  | ofNat m => exact c.positiveMultiplier r m
  | negSucc m => exact c.negativeMultiplier r (m+1)

def NativeCutoff.signedBudget (c : NativeCutoff A i K) (r : ℕ) : ℤ → ℝ
  | .ofNat m => c.positiveBudget r m
  | .negSucc m => c.positiveBudget r (m+1)

theorem NativeCutoff.signedMultiplier_bound (c : NativeCutoff A i K) (r : ℕ) (s : ℤ)
    (v : SignedFourier.Chart A.dimension r s) :
    ‖c.signedMultiplier r s v‖ ≤ c.signedBudget r s * ‖v‖ := by
  cases s with
  | ofNat m => exact c.positiveMultiplier_bound r m v
  | negSucc m => exact c.negativeMultiplier_bound r (m+1) v

/-- All three cutoffs in the same produced native nested system carry the
completed E12 bounds, with separately retained finite-order constants. -/
theorem NestedCutoffs.all_signed_bounds (c : NestedCutoffs A i K) (r : ℕ) (s : ℤ)
    (v : SignedFourier.Chart A.dimension r s) :
    ‖c.inner.signedMultiplier r s v‖ ≤ c.inner.signedBudget r s * ‖v‖ ∧
    ‖c.middle.signedMultiplier r s v‖ ≤ c.middle.signedBudget r s * ‖v‖ ∧
    ‖c.outer.signedMultiplier r s v‖ ≤ c.outer.signedBudget r s * ‖v‖ :=
  ⟨c.inner.signedMultiplier_bound r s v,c.middle.signedMultiplier_bound r s v,
    c.outer.signedMultiplier_bound r s v⟩

end P038.Cutoffs
