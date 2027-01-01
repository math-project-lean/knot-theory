import P037IncomingOriginalCapHodge
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 600000
set_option maxRecDepth 4096
open Set Function Filter Topology Manifold
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P037IncomingPaired
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ContractRevision20261110 SourceActualIncomingUnknotCollar001
open SourceActualIncomingGlobalMetric001 SourceOpenInclusionSmooth001
open P037IncomingOriginalCap P037IncomingGeometry P030ExactHodge
variable (center : incomingCapBall) (y : E4)
  (hy : y ∈ (incomingOriginalChart center).source)

include hy in
theorem original_point_value : (incomingOriginalChart center y).val=y :=
  (openInclusionPartialDiffeomorph_apply (𝓡 4) incomingCapBall center
    (incomingOriginalChart center y)).symm.trans ((incomingOriginalChart center).left_inv hy)

#print axioms original_point_value

include hy in
theorem ball_mem : y ∈ ballChart.target := by
  rw [ballChart,P037OpenPartial.inclusion_target]
  exact (original_point_value center y hy) ▸ (incomingOriginalChart center y).property

#print axioms ball_mem

include hy in
theorem original_point_eq_ball : incomingOriginalChart center y=ballChart.symm y := by
  apply Subtype.ext
  exact (original_point_value center y hy).trans (ballChart.right_inv (ball_mem center y hy)).symm

#print axioms original_point_eq_ball

include hy in
theorem original_tangent_identity :
    mfderiv (𝓡 4) (𝓡 4) (incomingOriginalChart center) y=ContinuousLinearMap.id ℝ E4 := by
  have H := P037MetricGluing.partial_right_tangent (𝓡 4) (𝓡 4)
    (incomingOriginalChart center).symm y hy
  have hd : mfderiv (𝓡 4) (𝓡 4) (incomingOriginalChart center).symm
      (incomingOriginalChart center y)=ContinuousLinearMap.id ℝ E4 := by
    change mfderiv (𝓡 4) (𝓡 4) (Subtype.val : incomingCapBall→E4) _=_
    exact GC01.openSubtype_mfderiv_identity (𝓡 4) incomingCapBall (incomingOriginalChart center y)
  apply ContinuousLinearMap.ext
  intro v
  have hv:=H v
  change (mfderiv (𝓡 4) (𝓡 4) (incomingOriginalChart center).symm
    (incomingOriginalChart center y))
    ((mfderiv (𝓡 4) (𝓡 4) (incomingOriginalChart center) y) v)=v at hv
  rw [hd] at hv
  exact hv


#print axioms original_point_value

#print axioms ball_mem

#print axioms original_point_eq_ball

#print axioms original_tangent_identity
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P037IncomingPaired
