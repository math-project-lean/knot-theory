import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01ActualCoverOverlapReadback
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



theorem actualCoverChart_model_base_readback (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ)
    (e : CapCyclicComplementCover x d n) (z : EuclideanHalfSpace 4)
    (hz : z ∈ (capFilledCoverChart x d n e).target) :
    (modelWithCornersEuclideanHalfSpace 4) z =
      (actualBallAmbientChart (capCoverBallProjection x d n e)).ambient
        (capBranchedProjection x d n ((capFilledCoverChart x d n e).symm z)).val := by
  have hs := capFilledCoverChart_projection_source x d n e _
    ((capFilledCoverChart x d n e).map_target hz)
  have hv := capFilledCoverChart_projection_value x d n e _
    ((capFilledCoverChart x d n e).map_target hz)
  have he := hv.symm.trans ((capFilledCoverChart x d n e).right_inv hz)
  have hi := congrArg (fun w : EuclideanHalfSpace 4 => (modelWithCornersEuclideanHalfSpace 4) w) he
  exact hi.symm.trans (actualBall_chart_value (capCoverBallProjection x d n e) _ hs)

theorem actualCoverOverlapAmbient_smoothAt (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ)
    (e f : CapCyclicComplementCover x d n) (z : EuclideanHalfSpace 4)
    (hz : z ∈ ((capFilledCoverChart x d n e).symm.trans (capFilledCoverChart x d n f)).source) :
    ContDiffAt ℝ ∞ (actualCoverOverlapAmbient x d n e f) ((modelWithCornersEuclideanHalfSpace 4) z) := by
  let A := actualBallAmbientChart (capCoverBallProjection x d n e)
  let B := actualBallAmbientChart (capCoverBallProjection x d n f)
  let b := capBranchedProjection x d n ((capFilledCoverChart x d n e).symm z)
  let I := modelWithCornersEuclideanHalfSpace 4
  have hs := actualCoverCoverTransition_base_sources x d n e f z hz
  have hAe : b.val ∈ A.ambient.source := by
    have h := hs.1
    change b ∈ (chartAt (EuclideanHalfSpace 4) (capCoverBallProjection x d n e)).source at h
    rwa [actualBall_chart_source] at h
  have hBf : b.val ∈ B.ambient.source := by
    have h := hs.2
    change b ∈ (chartAt (EuclideanHalfSpace 4) (capCoverBallProjection x d n f)).source at h
    rwa [actualBall_chart_source] at h
  have hv : I z = A.ambient b.val := actualCoverChart_model_base_readback x d n e z hz.1
  have ht : I z ∈ A.ambient.target := hv.symm ▸ A.ambient.map_source hAe
  have hi : A.ambient.symm (I z) = b.val :=
    (congrArg A.ambient.symm hv).trans (A.ambient.left_inv hAe)
  have hBs : A.ambient.symm (I z) ∈ B.ambient.source := hi.symm ▸ hBf
  exact ((B.smooth _ hBs).contDiffAt (B.ambient.open_source.mem_nhds hBs)).comp (I z)
    ((A.smooth_symm _ ht).contDiffAt (A.ambient.open_target.mem_nhds ht))

#print axioms actualCoverChart_model_base_readback
#print axioms actualCoverOverlapAmbient_smoothAt
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
