import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01ActualModelProjectionJacobian
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option maxHeartbeats 300000
open Set Function Topology Filter
open scoped ContDiff Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109
open SourceCapBranchedCarrier SourceActualCapNormalCharts SourceActualCapLocalNativeTube
open SourceCapNativeTubeDiffeomorph SourceCapHalfspaceModel SourceCapFullModelDiffeomorph
open SourceCapFilledChartedSpace SourceCapSmoothChartReadback
open SourceCapNativeChartSmoothTransition SourceCapAxisChartCompatibility


open SourceCapAxisCoverCompatibility

open SourceActualCapCyclicCover SourceCapCoverChartReadback SourceActualBallSmoothAtlas

theorem actualAxisCoverTransition_ambient_value (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
    (p : CapSurface x) (e : CapCyclicComplementCover x d n) (z : EuclideanHalfSpace 4)
    (hz : z ∈ ((capFilledAxisChart x d n hn p).symm.trans (capFilledCoverChart x d n e)).source) :
    (modelWithCornersEuclideanHalfSpace 4)
      (((capFilledAxisChart x d n hn p).symm.trans (capFilledCoverChart x d n e)) z) =
    (actualBallAmbientChart (capCoverBallProjection x d n e)).ambient
      (actualModelProjectionAmbient x d n p z) := by
  have hs := capFilledCoverChart_projection_source x d n e _ hz.2
  have hv := congrArg (fun w : EuclideanHalfSpace 4 => (modelWithCornersEuclideanHalfSpace 4) w)
    (capFilledCoverChart_projection_value x d n e _ hz.2)
  exact hv.trans (actualBall_chart_value (capCoverBallProjection x d n e)
    (capBranchedProjection x d n ((capFilledAxisChart x d n hn p).symm z)) hs)

theorem actualAxisCoverTransition_ambient_source (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
    (p : CapSurface x) (e : CapCyclicComplementCover x d n) (z : EuclideanHalfSpace 4)
    (hz : z ∈ ((capFilledAxisChart x d n hn p).symm.trans (capFilledCoverChart x d n e)).source) :
    actualModelProjectionAmbient x d n p z ∈
      (actualBallAmbientChart (capCoverBallProjection x d n e)).ambient.source := by
  have hs := capFilledCoverChart_projection_source x d n e _ hz.2
  change capBranchedProjection x d n ((capFilledAxisChart x d n hn p).symm z) ∈
    (chartAt (EuclideanHalfSpace 4) (capCoverBallProjection x d n e)).source at hs
  rw [actualBall_chart_source] at hs
  exact hs

#print axioms actualAxisCoverTransition_ambient_value
#print axioms actualAxisCoverTransition_ambient_source
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
