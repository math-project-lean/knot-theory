import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01ActualMixedOverlapTangent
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



def actualCoverChartCalibration (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ)
    (e : CapCyclicComplementCover x d n) (w : CapFilledCarrier x d n) : ℝ :=
  actualBallChartCalibration (capCoverBallProjection x d n e) (capBranchedProjection x d n w).val

theorem actualAxisCoverTransition_det (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
    (p : CapSurface x) (e : CapCyclicComplementCover x d n) (z : EuclideanHalfSpace 4)
    (hz : z ∈ ((capFilledAxisChart x d n hn p).symm.trans (capFilledCoverChart x d n e)).source) :
    (mfderiv (modelWithCornersEuclideanHalfSpace 4) (modelWithCornersEuclideanHalfSpace 4)
      ((capFilledAxisChart x d n hn p).symm.trans (capFilledCoverChart x d n e)) z).toLinearMap.det =
    actualBallChartJacobian (capCoverBallProjection x d n e) (actualModelProjectionAmbient x d n p z) *
      (actualModelProjectionLinear x d n p z).det := by
  have he : (mfderiv (modelWithCornersEuclideanHalfSpace 4) (modelWithCornersEuclideanHalfSpace 4)
      ((capFilledAxisChart x d n hn p).symm.trans (capFilledCoverChart x d n e)) z).toLinearMap =
      (fderiv ℝ (actualBallAmbientChart (capCoverBallProjection x d n e)).ambient
        (actualModelProjectionAmbient x d n p z)).toLinearMap.comp
          (actualModelProjectionLinear x d n p z) := by
    apply LinearMap.ext
    intro v
    exact actualAxisCoverTransition_tangent_chain x d n hn p e z hz v
  exact (congrArg LinearMap.det he).trans (LinearMap.det_comp _ _)

/-- Canonical mixed compatibility between the ORIGINAL filled axis and
cover charts, not a replacement atlas or a supplied positivity hypothesis. -/
theorem actualAxisCoverTransition_calibrated_positive (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
    (p : CapSurface x) (e : CapCyclicComplementCover x d n) (z : EuclideanHalfSpace 4)
    (hz : z ∈ ((capFilledAxisChart x d n hn p).symm.trans (capFilledCoverChart x d n e)).source) :
    0 < actualCoverChartCalibration x d n e ((capFilledAxisChart x d n hn p).symm z) *
      (mfderiv (modelWithCornersEuclideanHalfSpace 4) (modelWithCornersEuclideanHalfSpace 4)
        ((capFilledAxisChart x d n hn p).symm.trans (capFilledCoverChart x d n e)) z).toLinearMap.det *
      actualAxisChartCalibration x d n p ((capFullModelChart x d p).symm z) := by
  let a : CapSmoothFullDomain x d p := (capFullModelChart x d p).symm z
  have hs : z ∈ (capFullModelChart x d p).target := by
    have hs := hz.1
    change z ∈ (capFilledAxisChart x d n hn p).target at hs
    rwa [capFilledAxisChart_target] at hs
  have hi : capFullModelEmbedding x d p a = z := (capFullModelChart x d p).right_inv hs
  have hp := actualModelProjection_calibrated_positive x d n hn p a
    (capAxisCoverTransition_nonzero x d n hn p e z hz)
  have hl := congrArg (fun y => (actualModelProjectionLinear x d n p y).det) hi
  rw [hl] at hp
  have hb := actualBallChart_calibration_positive (capCoverBallProjection x d n e)
    (actualModelProjectionAmbient x d n p z)
    (actualAxisCoverTransition_ambient_source x d n hn p e z hz)
  rw [actualAxisCoverTransition_det x d n hn p e z hz]
  have he : actualCoverChartCalibration x d n e ((capFilledAxisChart x d n hn p).symm z) =
      actualBallChartCalibration (capCoverBallProjection x d n e) (actualModelProjectionAmbient x d n p z) := rfl
  rw [he]
  nlinarith [mul_pos hb hp]

#print axioms actualAxisCoverTransition_det
#print axioms actualAxisCoverTransition_calibrated_positive
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
