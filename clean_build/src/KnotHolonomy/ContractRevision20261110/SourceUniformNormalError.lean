import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.MeanValue

/-! A common normal-fibre error radius is selected before the tangential
and normal variables. The estimate uses the derivative on a whole joint
neighborhood, so no tangential displacement is incorrectly absorbed into
the vanishing normal radius. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
open Set Function Filter
open scoped Topology ContDiff

namespace KnotHolonomy.ContractRevision20261110.SourceUniformNormalError
variable {E F G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
local instance : NormedAddCommGroup ((E × F) →L[ℝ] G) := ContinuousLinearMap.toNormedAddCommGroup

theorem exists_uniform_normal_error_radius
    (f : E × F → G) (a : E) (D : (E × F) →L[ℝ] G)
    (hf : ContDiffAt ℝ 1 f (a,0)) (hd : HasFDerivAt f D (a,0))
    (ε : ℝ) (hε : 0<ε) :
    ∃ r : ℝ, 0<r ∧ ∀ u : E, dist u a<r → ∀ w : F, ‖w‖<r →
      ‖f (u,w)-f (u,0)-D (0,w)‖≤ε*‖w‖ := by
  obtain ⟨f',⟨U,hU,hdU⟩,hc⟩ :=
    (contDiffAt_succ_iff_hasFDerivAt (n := 0)).mp hf
  have hcenter : f' (a,0)=D := (hdU (a,0) (mem_of_mem_nhds hU)).unique hd
  have hclose : {p : E × F | ‖f' p-D‖<ε}∈𝓝 (a,0) := by
    have h := hc.continuousAt.preimage_mem_nhds
      (Metric.ball_mem_nhds (f' (a,0)) hε)
    simpa only [Metric.ball,preimage_setOf_eq,dist_eq_norm,hcenter] using h
  obtain ⟨R,hR,hball⟩ := Metric.mem_nhds_iff.mp (inter_mem hU hclose)
  let r : ℝ := R/2
  have hr : 0<r := half_pos hR
  have hrR : r<R := by dsimp [r]; linarith
  let ψ : E × F → G := fun p => f p-D p
  have hin (p : E × F) (hp : p∈Metric.closedBall (a,0) r) :
      p∈U ∧ ‖f' p-D‖<ε :=
    hball (Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hp).trans_lt hrR))
  have hψ (p : E × F) (hp : p∈Metric.closedBall (a,0) r) :
      HasFDerivAt ψ (f' p-D) p := (hdU p (hin p hp).1).sub D.hasFDerivAt
  have hbound : ∀ p∈Metric.closedBall (a,0) r, ‖fderiv ℝ ψ p‖≤ε := by
    intro p hp
    rw [(hψ p hp).fderiv]
    exact (hin p hp).2.le
  refine ⟨r,hr,?_⟩
  intro u hu w hw
  have hx : (u,w)∈Metric.closedBall (a,0) r := by
    rw [Metric.mem_closedBall,Prod.dist_eq,dist_zero_right]
    exact max_le hu.le hw.le
  have hy : (u,(0 : F))∈Metric.closedBall (a,0) r := by
    rw [Metric.mem_closedBall,Prod.dist_eq,dist_self]
    exact max_le hu.le hr.le
  have he := Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
    (fun p hp => (hψ p hp).differentiableAt) hbound
    (convex_closedBall (a,(0 : F)) r) hy hx
  have hD : D (u,w)-D (u,0)=D (0,w) := by
    rw [←map_sub]
    congr 1
    simp
  have hread : ψ (u,w)-ψ (u,0)=f (u,w)-f (u,0)-D (0,w) := by
    dsimp only [ψ]
    rw [←hD]
    abel
  rw [hread] at he
  simpa only [Prod.mk_sub_mk,sub_self,sub_zero,Prod.norm_def,norm_zero,
    max_eq_right (norm_nonneg w)] using he

end KnotHolonomy.ContractRevision20261110.SourceUniformNormalError
