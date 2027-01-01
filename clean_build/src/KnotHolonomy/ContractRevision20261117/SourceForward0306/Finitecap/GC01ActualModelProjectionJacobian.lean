import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01ActualModelProjection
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

theorem actualModelProjection_linear_factor (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ) (p : CapSurface x)
    (a : CapSmoothFullDomain x d p) (ha : a.2.val ≠ 0) :
    (actualModelProjectionLinear x d n p (capFullModelEmbedding x d p a)).comp
      (actualFullModelLinear x d p a) = actualFullChartProjectionLinear x d n p a := by
  apply LinearMap.ext
  intro v
  exact actualModelProjection_tangent_chain x d n p a ha (nativeCapModelCoordinates.symm v)

theorem actualModelProjection_det (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
    (p : CapSurface x) (a : CapSmoothFullDomain x d p) (ha : a.2.val ≠ 0) :
    (actualModelProjectionLinear x d n p (capFullModelEmbedding x d p a)).det =
      (actualModelTubeLinear x d p
        (capFullModelEmbedding x d p (capFullLocalProductCover x d n p a))).det * (n : ℝ) := by
  apply mul_right_cancel₀ (actualFullModelJacobian_ne_zero x d p a)
  calc
    _ = ((actualModelProjectionLinear x d n p (capFullModelEmbedding x d p a)).comp
          (actualFullModelLinear x d p a)).det := (LinearMap.det_comp _ _).symm
    _ = (actualFullChartProjectionLinear x d n p a).det :=
      congrArg LinearMap.det (actualModelProjection_linear_factor x d n p a ha)
    _ = actualTubeAmbientJacobian x d p (capFullLocalProductCover x d n p a) * (n : ℝ) :=
      actualFullChartProjection_det x d n p a ha
    _ = _ := by
      rw [←actualModelTube_det_factor x d p (capFullLocalProductCover x d n p a),
        actualFullModelLinear_cover_invariant]
      ring

theorem actualModelProjection_calibrated_positive (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
    (p : CapSurface x) (a : CapSmoothFullDomain x d p) (ha : a.2.val ≠ 0) :
    0 < actualAxisChartCalibration x d n p a *
      (actualModelProjectionLinear x d n p (capFullModelEmbedding x d p a)).det := by
  rw [actualAxisCalibration_model_readback,actualModelProjection_det x d n hn p a ha]
  have hp := jacobianCalibration_mul_pos _
    (actualModelTube_det_ne_zero x d p (capFullLocalProductCover x d n p a))
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  simpa only [mul_assoc] using mul_pos hp hnr

#print axioms actualModelProjection_det
#print axioms actualModelProjection_calibrated_positive
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
