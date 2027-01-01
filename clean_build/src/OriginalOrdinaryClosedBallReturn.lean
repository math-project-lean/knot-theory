import OriginalOutgoingOrdinaryMetricLength
import OriginalOutgoingCoverDomainReadback
noncomputable section
set_option autoImplicit false
open Set Function Filter Topology Manifold MeasureTheory Bundle
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts SourceCapBranchedCarrier SourceActualSeifertCap
open SourceActualBallSmoothInclusion SourceActualCapEvenlyCovered
open KnotHolonomy.ContractRevision20261110
open SourceActualCapOrdinaryMetric001 SourceActualTwoCapComplement SourceActualCapAttachment
open KnotHolonomy.Geometry.SeifertRadialPushIn (ClosedBall4)
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)

def originalOrdinaryBallRegion : Set ClosedBall4 :=
    {q | q.val∈Metric.ball (0:E4) 1} ∩ (capPuncturedBallOpen x d)

theorem originalOrdinaryBallRegion_open : IsOpen (originalOrdinaryBallRegion x d) :=
    (Metric.isOpen_ball.preimage continuous_subtype_val).inter (capPuncturedBallOpen x d).isOpen

def originalOrdinaryBallReturn (a:outgoingComplementOpen x d) (q:ClosedBall4) :
    outgoingComplementOpen x d := by
  classical
  exact if h:q∈originalOrdinaryBallRegion x d then ⟨⟨q.val,h.1⟩,h.2⟩ else a

theorem originalOrdinaryBallReturn_left (a b:outgoingComplementOpen x d) :
    originalOrdinaryBallReturn x d a (actualOutgoingClosedBallPoint x d b)=b := by
  have hb: actualOutgoingClosedBallPoint x d b∈originalOrdinaryBallRegion x d:=⟨b.val.property,b.property⟩
  unfold originalOrdinaryBallReturn; rw [dite_eq_left hb]; rfl

theorem originalOrdinaryBallReturn_right (a:outgoingComplementOpen x d) {q:ClosedBall4}
    (hq:q∈originalOrdinaryBallRegion x d) :
    actualOutgoingClosedBallPoint x d (originalOrdinaryBallReturn x d a q)=q := by
  apply Subtype.ext
  simp [originalOrdinaryBallReturn,hq,actualOutgoingClosedBallPoint]

theorem originalOrdinaryBallReturn_smoothAt (a:outgoingComplementOpen x d) {q:ClosedBall4}
    (hq:q∈originalOrdinaryBallRegion x d) :
    ContMDiffAt (𝓡∂ 4) (𝓡 4) ∞ (originalOrdinaryBallReturn x d a) q := by
  apply (ChartedSpace.liftPropWithinAt_subtypeVal_comp_iff _ _ _).1
  apply (ChartedSpace.liftPropWithinAt_subtypeVal_comp_iff _ _ _).1
  apply (actualBallSubtype_contMDiff q).congr_of_eventuallyEq
  filter_upwards [(originalOrdinaryBallRegion_open x d).mem_nhds hq] with p hp
  exact congrArg Subtype.val (originalOrdinaryBallReturn_right x d a hp)

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
