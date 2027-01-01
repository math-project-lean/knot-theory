import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01ActualCoverCalibrationContinuity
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


def actualCoverOverlapAmbient (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ)
    (e f : CapCyclicComplementCover x d n) (z : E4) : E4 :=
  (actualBallAmbientChart (capCoverBallProjection x d n f)).ambient
    ((actualBallAmbientChart (capCoverBallProjection x d n e)).ambient.symm z)

theorem actualCoverCoverTransition_ambient_value (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ)
    (e f : CapCyclicComplementCover x d n) (z : EuclideanHalfSpace 4)
    (hz : z ∈ ((capFilledCoverChart x d n e).symm.trans (capFilledCoverChart x d n f)).source) :
    (modelWithCornersEuclideanHalfSpace 4)
      (((capFilledCoverChart x d n e).symm.trans (capFilledCoverChart x d n f)) z) =
    actualCoverOverlapAmbient x d n e f ((modelWithCornersEuclideanHalfSpace 4) z) := by
  have hs := capFilledCoverChart_projection_source x d n f _ hz.2
  have hv := congrArg (fun w : EuclideanHalfSpace 4 => (modelWithCornersEuclideanHalfSpace 4) w)
    (capFilledCoverChart_projection_value x d n f _ hz.2)
  have hc := actualBall_chart_value (capCoverBallProjection x d n f)
    (capBranchedProjection x d n ((capFilledCoverChart x d n e).symm z)) hs
  have he := congrArg
    (fun b : KnotHolonomy.Geometry.SeifertRadialPushIn.ClosedBall4 => b.val)
    (capFilledCoverChart_projection_inverse x d n e z hz.1)
  have hi := actualBall_chart_inverse_value (capCoverBallProjection x d n e) z
    (capFilledCoverChart_target_subset x d n e hz.1)
  exact hv.trans (hc.trans (congrArg
    (actualBallAmbientChart (capCoverBallProjection x d n f)).ambient (he.trans hi)))

theorem actualCoverCoverTransition_base_sources (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ)
    (e f : CapCyclicComplementCover x d n) (z : EuclideanHalfSpace 4)
    (hz : z ∈ ((capFilledCoverChart x d n e).symm.trans (capFilledCoverChart x d n f)).source) :
    let b := capBranchedProjection x d n ((capFilledCoverChart x d n e).symm z)
    b ∈ (capCoverBaseChart x d n e).source ∧ b ∈ (capCoverBaseChart x d n f).source :=
  ⟨capFilledCoverChart_projection_source x d n e _ ((capFilledCoverChart x d n e).map_target hz.1),
    capFilledCoverChart_projection_source x d n f _ hz.2⟩

#print axioms actualCoverCoverTransition_ambient_value
#print axioms actualCoverCoverTransition_base_sources
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
