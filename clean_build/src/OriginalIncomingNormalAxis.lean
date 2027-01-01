import KnotHolonomy.ContractRevision20261111.SourceActualTwoCapMetricMeasure013
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology Manifold
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ContractRevision20261109.SourceUnknotNormalCoordinates
open KnotHolonomy.ContractRevision20261110
open SourceActualIncomingUnknotCollar001 SourceActualIncomingBallNative001

theorem originalIncomingBall_axis_iff (q : incomingCapBall) :
    q∈incomingCapDivisor ↔ incomingNormalCoordinate q.val=0 :=
  (incomingNormalCoordinate_zero_iff q.val).symm

theorem originalIncomingNormalShift_readback (v : E4) (w : ℂ) :
    incomingNormalCoordinate (v+incomingNormalEmbedding w)=incomingNormalCoordinate v+w ∧
    incomingPlaneProjection (v+incomingNormalEmbedding w)=incomingPlaneProjection v := by
  constructor
  · rw [map_add,incomingNormalCoordinate_embedding]
  · rw [map_add,incomingPlaneProjection_embedding,add_zero]

theorem originalIncomingNormalShift_axis_iff (q : incomingCapBall) (w : ℂ)
    (hw : q.val+incomingNormalEmbedding w ∈ Metric.ball (0:E4) 1) :
    (⟨q.val+incomingNormalEmbedding w,hw⟩ : incomingCapBall) ∈ incomingCapDivisor ↔
      incomingNormalCoordinate q.val+w=0 := by
  rw [originalIncomingBall_axis_iff]
  change incomingNormalCoordinate (q.val+incomingNormalEmbedding w)=0 ↔ _
  rw [(originalIncomingNormalShift_readback q.val w).1]

theorem originalIncomingNormalShift_displacement (v : E4) (w : ℂ) :
    dist (v+incomingNormalEmbedding w) v=‖w‖ := by
  rw [dist_eq_norm,add_sub_cancel_left,incomingNormalEmbedding.norm_map]

theorem originalIncomingProjection_puncture_iff (n : ℕ) (q : incomingCapBall) :
    incomingNativeBallMap n q ∉ incomingCapDivisor ↔ incomingNormalCoordinate q.val≠0 := by
  rw [incomingNativeBallMap_divisor_iff,originalIncomingBall_axis_iff]
#print axioms originalIncomingBall_axis_iff
#print axioms originalIncomingNormalShift_axis_iff
#print axioms originalIncomingNormalShift_displacement
#print axioms originalIncomingProjection_puncture_iff
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
