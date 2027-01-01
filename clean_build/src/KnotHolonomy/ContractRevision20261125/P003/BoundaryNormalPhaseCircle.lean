import KnotHolonomy.ContractRevision20261125.P003.BoundaryNormalOrthogonalManifold
import KnotHolonomy.ContractRevision20261125.P003.BoundaryLocalRootLift

/-! Local smoothness into the actual Circle follows from the actual complex
coefficients through a rotated logarithm. No global logarithm is asserted. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open Set Function Filter Manifold
open scoped Topology ContDiff Manifold

namespace KnotHolonomy.ContractRevision20261125.P003.BoundaryNormalPhaseCircle
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development
open SmoothTorusDescent
open BoundaryNormalOrthogonal BoundaryNormalOrthogonalFamily

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ V H)
  {B : Type*} [TopologicalSpace B] [ChartedSpace H B]

theorem circle_contMDiffAt_of_coe (c : B → Circle) (b₀ : B)
    (hc : ContMDiffAt I 𝓘(ℝ,ℂ) ∞ (fun b => (c b : ℂ)) b₀) :
    ContMDiffAt I (𝓡 1) ∞ c b₀ := by
  let a := Complex.arg (c b₀ : ℂ)
  let R := fun b => (((Circle.exp a)⁻¹ : Circle) : ℂ) * (c b : ℂ)
  have hR : ContMDiffAt I 𝓘(ℝ,ℂ) ∞ R b₀ :=
    (show ContDiff ℝ ∞ (fun z : ℂ => (((Circle.exp a)⁻¹ : Circle) : ℂ) * z) from
      contDiff_const.mul contDiff_id).comp_contMDiffAt hc
  have hR0 : R b₀ = 1 := by
    change (((Circle.exp (Complex.arg (c b₀ : ℂ)))⁻¹ : Circle) : ℂ) * (c b₀ : ℂ) = 1
    rw [Circle.exp_arg]
    simp only [Circle.coe_inv,inv_mul_cancel₀ (Circle.coe_ne_zero _)]
  have hlog : ContMDiffAt 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ Complex.log (R b₀) := by
    rw [hR0]
    exact ((Complex.contDiffAt_log Complex.one_mem_slitPlane).restrict_scalars ℝ).contMDiffAt
  have him := Complex.imCLM.contMDiff.contMDiffAt.comp b₀ (hlog.comp b₀ hR)
  have ha : ContMDiffAt I 𝓘(ℝ,ℝ) ∞ (fun _ : B => a) b₀ := contMDiffAt_const
  have he := contMDiff_circleExp.contMDiffAt.comp b₀ (ha.add him)
  convert he using 1
  funext b
  simpa only [circleLocalLift, Function.comp_apply, Pi.add_apply,
    ContinuousLinearMap.coe_coe, Complex.imCLM_apply, Complex.log_im,
    Circle.coe_mul, R] using (circleLocalLift_projects a (c b)).symm

theorem phase_circle_contMDiffAt (O : B → E2 ≃ₗᵢ[ℝ] E2) (b₀ : B)
    (hO : ContMDiffAt I 𝓘(ℝ,E2 →L[ℝ] E2) ∞ (linearField O) b₀) :
    ContMDiffAt I (𝓡 1) ∞ (fun b => phase (O b)) b₀ :=
  circle_contMDiffAt_of_coe I _ b₀
    (BoundaryNormalOrthogonalManifold.phase_contMDiffAt I O b₀ hO)

#print axioms phase_circle_contMDiffAt

end KnotHolonomy.ContractRevision20261125.P003.BoundaryNormalPhaseCircle
