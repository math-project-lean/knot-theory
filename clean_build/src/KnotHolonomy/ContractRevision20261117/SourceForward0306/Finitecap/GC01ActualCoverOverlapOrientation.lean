import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01ActualCoverOverlapTangent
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





theorem actualCoverCoverTransition_calibrated_positive (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ)
    (e f : CapCyclicComplementCover x d n) (z : EuclideanHalfSpace 4)
    (hz : z ∈ ((capFilledCoverChart x d n e).symm.trans (capFilledCoverChart x d n f)).source) :
    0 < actualCoverChartCalibration x d n f ((capFilledCoverChart x d n e).symm z) *
      (mfderiv (modelWithCornersEuclideanHalfSpace 4) (modelWithCornersEuclideanHalfSpace 4)
        ((capFilledCoverChart x d n e).symm.trans (capFilledCoverChart x d n f)) z).toLinearMap.det *
      actualCoverChartCalibration x d n e ((capFilledCoverChart x d n e).symm z) := by
  let b := capBranchedProjection x d n ((capFilledCoverChart x d n e).symm z)
  have hs := actualCoverCoverTransition_base_sources x d n e f z hz
  have hp := actualBall_overlap_calibrated_positive
    (capCoverBallProjection x d n e) (capCoverBallProjection x d n f) b hs.1 hs.2
  have hi := actualCoverChart_model_base_readback x d n e z hz.1
  rw [actualCoverCoverTransition_det x d n e f z hz]
  have he := congrArg (fun y : E4 =>
    actualBallChartCalibration (capCoverBallProjection x d n f) b.val *
      (fderiv ℝ (actualCoverOverlapAmbient x d n e f) y).toLinearMap.det *
        actualBallChartCalibration (capCoverBallProjection x d n e) b.val) hi
  exact he.symm ▸ hp

#print axioms actualCoverCoverTransition_calibrated_positive
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
