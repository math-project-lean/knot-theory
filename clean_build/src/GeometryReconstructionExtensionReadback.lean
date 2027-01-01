import GeometryLocalizedCompletion
import OriginalReconstructionExtension
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 150000
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open NativeCompactMultipliers
namespace P038.ReconstructionExtensionReadback
universe u v
variable {H : Type u} [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
  {d r m : ℕ}

theorem core (R : SchwartzGraphCore d r m →ₗ[ℝ] H)
    (hR : ∃ c : ℝ, 0 ≤ c ∧ ∀ f : SchwartzGraphCore d r m,
      ‖R f‖ ≤ c * ‖(f : SchwartzGraphCompletion d r m)‖)
    (f : SchwartzGraphCore d r m) :
    P038.OriginalReconstructionExtension.complete R (f : SchwartzGraphCompletion d r m) = R f := by
  obtain ⟨c,hc,hR⟩ := hR
  exact P038.OriginalReconstructionExtension.complete_core R c hR f

variable {W : Type v} [AddCommGroup W] [Module ℝ W]

theorem original (J : W →ₗ[ℝ] H) (R : SchwartzGraphCore d r m →ₗ[ℝ] W)
    (hR : ∃ c : ℝ, 0 ≤ c ∧ ∀ f : SchwartzGraphCore d r m,
      ‖(P038.LocalizedCompletion.stageInsertion J) (R f)‖ ≤
        c * ‖(f : SchwartzGraphCompletion d r m)‖)
    (f : SchwartzGraphCore d r m) :
    (P038.OriginalReconstructionExtension.complete
      ((P038.LocalizedCompletion.stageInsertion J).comp R)
      (f : SchwartzGraphCompletion d r m)).val = J (R f) :=
  congrArg Subtype.val (core ((P038.LocalizedCompletion.stageInsertion J).comp R) hR f)

end P038.ReconstructionExtensionReadback
