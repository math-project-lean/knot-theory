import GeometryLocalizedCompletion
import OriginalReconstructionExtension

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 200000
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open NativeCompactMultipliers
namespace P038.ReconstructionBoundTransfer
universe u v w
variable {W : Type u} [AddCommGroup W] [Module ℝ W]
  {H : Type v} [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
  {Y : Type w} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {d r m : ℕ}

/-- Transfer the proved ordinary-chart bound to the inherited original
physical norm, keeping the actual dense core reconstruction unchanged. -/
theorem bound (J : W →ₗ[ℝ] H) (T : W →ₗ[ℝ] Y)
    (R : SchwartzGraphCore d r m →ₗ[ℝ] W)
    (S : SchwartzGraphCore d r m →ₗ[ℝ] Y)
    (hJ : ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ s : W,
      ‖T s‖ ≤ a * ‖J s‖ ∧ ‖J s‖ ≤ b * ‖T s‖)
    (hS : ∃ c : ℝ, 0 ≤ c ∧ ∀ f : SchwartzGraphCore d r m,
      ‖S f‖ ≤ c * ‖(f : SchwartzGraphCompletion d r m)‖)
    (hTR : ∀ f, T (R f) = S f) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ f : SchwartzGraphCore d r m,
      ‖(P038.LocalizedCompletion.stageInsertion J) (R f)‖ ≤
        c * ‖(f : SchwartzGraphCompletion d r m)‖ := by
  obtain ⟨a,b,ha,hb,hJ⟩ := hJ
  obtain ⟨c,hc,hS⟩ := hS
  refine ⟨b*c,mul_nonneg hb.le hc,?_⟩
  intro f
  change ‖J (R f)‖ ≤ _
  calc
    ‖J (R f)‖ ≤ b * ‖T (R f)‖ := (hJ (R f)).2
    _ = b * ‖S f‖ := congrArg (fun y : Y => b * ‖y‖) (hTR f)
    _ ≤ b * (c * ‖(f : SchwartzGraphCompletion d r m)‖) :=
      mul_le_mul_of_nonneg_left (hS f) hb.le
    _ = _ := (mul_assoc _ _ _).symm

end P038.ReconstructionBoundTransfer
