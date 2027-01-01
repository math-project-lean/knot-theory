import GeometryLocalizedCompletion
import ReconstructedNegativeFourier

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
open Set Function
namespace P038.LocalizedDualTransport
universe u v
variable {H : Type u} {J : Type v}
  [NormedAddCommGroup H] [NormedSpace ℝ H]
  [NormedAddCommGroup J] [NormedSpace ℝ J]

/-- The real inverse transpose of the proved original positive chart map.
The target remains its exact closed range, with the inherited original norm. -/
def inverseTranspose (e : H ≃L[ℝ] J) : StrongDual ℝ H ≃L[ℝ] StrongDual ℝ J :=
  e.arrowCongr (ContinuousLinearEquiv.refl ℝ ℝ)

theorem inverseTranspose_apply (e : H ≃L[ℝ] J) (T : StrongDual ℝ H) (v : J) :
    inverseTranspose e T v = T (e.symm v) := rfl

theorem inverseTranspose_pairing (e : H ≃L[ℝ] J) (T : StrongDual ℝ H) (v : H) :
    inverseTranspose e T (e v) = T v := by
  rw [inverseTranspose_apply,e.symm_apply_apply]

theorem inverseTranspose_inverse_pairing (e : H ≃L[ℝ] J) (T : StrongDual ℝ J) (v : J) :
    (inverseTranspose e).symm T (e.symm v) = T v := by
  change T (e (e.symm v)) = T v
  rw [e.apply_symm_apply]

theorem inverseTranspose_bound (e : H ≃L[ℝ] J) (T : StrongDual ℝ H) :
    ‖inverseTranspose e T‖ ≤ ‖e.symm.toContinuousLinearMap‖ * ‖T‖ := by
  change ‖T.comp e.symm.toContinuousLinearMap‖ ≤ _
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans_eq (mul_comm _ _)

theorem inverseTranspose_reverse_bound (e : H ≃L[ℝ] J) (T : StrongDual ℝ H) :
    ‖T‖ ≤ ‖e.toContinuousLinearMap‖ * ‖inverseTranspose e T‖ := by
  have h : T = (inverseTranspose e T).comp e.toContinuousLinearMap := by
    ext v
    exact (inverseTranspose_pairing e T v).symm
  calc
    _ = ‖(inverseTranspose e T).comp e.toContinuousLinearMap‖ := congrArg norm h
    _ ≤ ‖inverseTranspose e T‖ * ‖e.toContinuousLinearMap‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ = _ := mul_comm _ _

end P038.LocalizedDualTransport
