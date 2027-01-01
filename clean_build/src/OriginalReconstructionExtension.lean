import ReconstructedNegativeFourier
import Mathlib.Analysis.Normed.Operator.Extend

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open NativeCompactMultipliers NativeWeakJetFaithfulness
namespace P038.OriginalReconstructionExtension

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
  {d r m : ℕ}

def insert : SchwartzGraphCore d r m →ₗ[ℝ] SchwartzGraphCompletion d r m :=
  UniformSpace.Completion.toComplL.toLinearMap

/-- Completion of the actual bounded compact packet reconstruction, along
the original dense Schwartz insertion. No arbitrary functional extension. -/
def complete (R : SchwartzGraphCore d r m →ₗ[ℝ] H) :
    SchwartzGraphCompletion d r m →L[ℝ] H := R.extendOfNorm insert

theorem complete_core (R : SchwartzGraphCore d r m →ₗ[ℝ] H)
    (C : ℝ) (hC : ∀ f, ‖R f‖ ≤ C * ‖(f : SchwartzGraphCompletion d r m)‖)
    (f : SchwartzGraphCore d r m) : complete R (f : SchwartzGraphCompletion d r m) = R f :=
  R.extendOfNorm_eq (schwartzGraphCompletion_dense d r m) ⟨C,hC⟩ f

theorem complete_bound (R : SchwartzGraphCore d r m →ₗ[ℝ] H)
    (C : ℝ) (hC : ∀ f, ‖R f‖ ≤ C * ‖(f : SchwartzGraphCompletion d r m)‖)
    (u : SchwartzGraphCompletion d r m) : ‖complete R u‖ ≤ C * ‖u‖ :=
  R.norm_extendOfNorm_apply_le (schwartzGraphCompletion_dense d r m) C hC u

theorem complete_opNorm (R : SchwartzGraphCore d r m →ₗ[ℝ] H)
    (C : ℝ) (hC0 : 0 ≤ C) (hC : ∀ f, ‖R f‖ ≤ C * ‖(f : SchwartzGraphCompletion d r m)‖) :
    ‖complete R‖ ≤ C := R.opNorm_extendOfNorm_le (schwartzGraphCompletion_dense d r m) hC0 hC

theorem original_dual_test (R : SchwartzGraphCore d r m →ₗ[ℝ] H)
    (C : ℝ) (hC : ∀ f, ‖R f‖ ≤ C * ‖(f : SchwartzGraphCompletion d r m)‖)
    (T : StrongDual ℝ H) (f : SchwartzGraphCore d r m) :
    P038.ReconstructedNegativeFourier.fromReconstruction (complete R) T
      (f : SchwartzGraphCompletion d r m) = T (R f) := by
  change T (complete R (f : SchwartzGraphCompletion d r m)) = _
  rw [complete_core R C hC]

end P038.OriginalReconstructionExtension
