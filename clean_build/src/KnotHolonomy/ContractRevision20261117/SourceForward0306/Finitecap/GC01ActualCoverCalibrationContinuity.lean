import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01ActualMixedOverlapOrientation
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




theorem actualCoverChartCalibration_inverse_readback (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ)
    (e : CapCyclicComplementCover x d n) (z : EuclideanHalfSpace 4)
    (hz : z ∈ (capFilledCoverChart x d n e).target) :
    actualCoverChartCalibration x d n e ((capFilledCoverChart x d n e).symm z) =
      actualBallChartCalibration (capCoverBallProjection x d n e)
        ((capCoverBaseChart x d n e).symm z).val :=
  congrArg (fun b : KnotHolonomy.Geometry.SeifertRadialPushIn.ClosedBall4 => actualBallChartCalibration (capCoverBallProjection x d n e) b.val)
    (capFilledCoverChart_projection_inverse x d n e z hz)

theorem actualCoverChartCalibration_locallyConstant (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ)
    (e : CapCyclicComplementCover x d n) (z : EuclideanHalfSpace 4)
    (hz : z ∈ (capFilledCoverChart x d n e).target) :
    ∀ᶠ y in 𝓝 z,
      actualCoverChartCalibration x d n e ((capFilledCoverChart x d n e).symm y) =
        actualCoverChartCalibration x d n e ((capFilledCoverChart x d n e).symm z) := by
  let B := capCoverBaseChart x d n e
  have hb : z ∈ B.target := capFilledCoverChart_target_subset x d n e hz
  have hs : (B.symm z).val ∈ (actualBallAmbientChart (capCoverBallProjection x d n e)).ambient.source := by
    have hs := B.map_target hb
    change B.symm z ∈ (chartAt (EuclideanHalfSpace 4) (capCoverBallProjection x d n e)).source at hs
    rwa [actualBall_chart_source] at hs
  have hi := (B.continuousOn_invFun z hb).continuousAt (B.open_target.mem_nhds hb)
  have hc := continuous_subtype_val.continuousAt.comp hi
  have he := hc.eventually
    (actualBallChart_calibration_locallyConstant (capCoverBallProjection x d n e) (B.symm z).val hs)
  filter_upwards [he,(capFilledCoverChart x d n e).open_target.mem_nhds hz] with y hy hyt
  exact (actualCoverChartCalibration_inverse_readback x d n e y hyt).trans
    (hy.trans (actualCoverChartCalibration_inverse_readback x d n e z hz).symm)

#print axioms actualCoverChartCalibration_inverse_readback
#print axioms actualCoverChartCalibration_locallyConstant
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
