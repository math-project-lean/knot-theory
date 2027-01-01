import NegativeMatrixMultiplier
import SignedFourier

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
open scoped ContDiff
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open NativeEuclideanL2
open P038.FourierCompletedMatrix P038.NegativeMatrixMultiplier P038.SignedFourier
namespace P038.SignedMatrixMultiplier
variable {d r t : ℕ}

/-- The signed multiplier uses the original positive completion or its
literal real transpose, with only finite coefficient regularity. -/
def multiplier (s : ℤ) (A : NativeE d → (NativeE r →L[ℝ] NativeE t))
    (hA : ContDiff ℝ (s.natAbs : ℕ∞) A) (K : Set (NativeE d)) (hK : IsCompact K)
    (hAK : tsupport A ⊆ K) : Chart d r s →L[ℝ] Chart d t s := by
  cases s with
  | ofNat m => exact completedCompactMatrix A hA K hK hAK
  | negSucc m => exact negativeCompactMatrix A hA K hK hAK

def budget (s : ℤ) (A : NativeE d → (NativeE r →L[ℝ] NativeE t))
    (hA : ContDiff ℝ (s.natAbs : ℕ∞) A) (K : Set (NativeE d)) (hK : IsCompact K)
    (hAK : tsupport A ⊆ K) : ℝ := by
  cases s with
  | ofNat m => exact completedMatrixConstant d m (coefficientBound A hA K hK hAK)
  | negSucc m =>
      exact completedMatrixConstant d (m+1)
        (coefficientBound (adjointField A) (adjointField_smooth A hA) K hK
        (adjointField_support A K hK.isClosed hAK))

theorem budget_nonneg (s : ℤ) (A : NativeE d → (NativeE r →L[ℝ] NativeE t))
    (hA : ContDiff ℝ (s.natAbs : ℕ∞) A) (K : Set (NativeE d)) (hK : IsCompact K)
    (hAK : tsupport A ⊆ K) : 0 ≤ budget s A hA K hK hAK := by
  cases s <;> exact Real.sqrt_nonneg _

theorem multiplier_bound (s : ℤ) (A : NativeE d → (NativeE r →L[ℝ] NativeE t))
    (hA : ContDiff ℝ (s.natAbs : ℕ∞) A) (K : Set (NativeE d)) (hK : IsCompact K)
    (hAK : tsupport A ⊆ K) (u : Chart d r s) :
    ‖multiplier s A hA K hK hAK u‖ ≤ budget s A hA K hK hAK * ‖u‖ := by
  cases s with
  | ofNat m => exact productCompletion_bound A hA K hK hAK u
  | negSucc m => exact negativeCompactMatrix_bound A hA K hK hAK u

/-- E10/E11 Fourier coordinates and E12/E13 yield the actual signed
weighted-Fourier multiplier estimate, retaining each finite-order constant. -/
theorem weightedFourier_bound (s : ℤ) (A : NativeE d → (NativeE r →L[ℝ] NativeE t))
    (hA : ContDiff ℝ (s.natAbs : ℕ∞) A) (K : Set (NativeE d)) (hK : IsCompact K)
    (hAK : tsupport A ⊆ K) (u : Chart d r s) :
    ‖coordinates d t s (multiplier s A hA K hK hAK u)‖ ≤
      (forwardBound s * budget s A hA K hK hAK * inverseBound s) * ‖coordinates d r s u‖ := by
  calc
    _ ≤ forwardBound s * ‖multiplier s A hA K hK hAK u‖ := (coordinate_bounds d t s _).1
    _ ≤ forwardBound s * (budget s A hA K hK hAK * ‖u‖) :=
      mul_le_mul_of_nonneg_left (multiplier_bound s A hA K hK hAK u) (forwardBound_nonneg s)
    _ ≤ forwardBound s * (budget s A hA K hK hAK * (inverseBound s * ‖coordinates d r s u‖)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (coordinate_bounds d r s u).2 (budget_nonneg s A hA K hK hAK))
        (forwardBound_nonneg s)
    _ = _ := by ring

/-- The original P038 coefficient budget; each s keeps its own M_s. -/
def M (d : ℕ) (s : ℤ) : ℕ := 1 + (d + max s.natAbs (s+1).natAbs) / 2

def requiredJets (d : ℕ) (s : ℤ) : ℕ := max (2 * M d s + 2) (s.natAbs + 2)

theorem requiredJets_sufficient (d : ℕ) (s : ℤ) : s.natAbs ≤ requiredJets d s := by
  exact (Nat.le_add_right _ 2).trans (Nat.le_max_right _ _)

/-- All requested finite intervals are covered with their original individual
order budgets; no upper-bound hypothesis on k changes the carrier. -/
theorem original_finite_order_bound (k : ℕ) (hk : 1 ≤ k) (s : ℤ)
    (hs : 1-(k:ℤ) ≤ s ∧ s ≤ (k:ℤ)+2)
    (A : NativeE d → (NativeE r →L[ℝ] NativeE t))
    (hA : ContDiff ℝ (requiredJets d s : ℕ∞) A)
    (K : Set (NativeE d)) (hK : IsCompact K) (hAK : tsupport A ⊆ K) (u : Chart d r s) :
    let hAs := hA.of_le (show (s.natAbs : ℕ∞ω) ≤ (requiredJets d s : ℕ∞ω) by
      exact_mod_cast requiredJets_sufficient d s)
    ‖multiplier s A hAs K hK hAK u‖ ≤ budget s A hAs K hK hAK * ‖u‖ :=
  multiplier_bound s A _ K hK hAK u

end P038.SignedMatrixMultiplier
