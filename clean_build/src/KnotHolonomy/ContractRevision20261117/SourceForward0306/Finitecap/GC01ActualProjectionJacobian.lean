import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01ActualTubeCalibrationDescent
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01ActualProductCoverTangent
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
open SourceCapNativeTubeDiffeomorph SourceCapHalfspaceModel SourceCapAxisCoverCompatibility

def actualFullChartProjectionAmbient (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ) (p : CapSurface x)
    (a : CapSmoothFullDomain x d p) : E4 :=
  (capBranchedProjection x d n (capFullChartMap x d n p a)).val

theorem actualFullChartProjection_tangent_chain (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ)
    (p : CapSurface x) (a : CapSmoothFullDomain x d p) (ha : a.2.val ≠ 0)
    (v : E2 × E2) :
    (mfderiv NativeCapProductModel (modelWithCornersSelf ℝ E4)
      (actualFullChartProjectionAmbient x d n p) a) v =
    (mfderiv NativeCapProductModel (modelWithCornersSelf ℝ E4)
      (fun b : CapSmoothFullDomain x d p => (capLocalNativeTube x d p b).val)
      (capFullLocalProductCover x d n p a : CapSmoothFullDomain x d p))
    ((mfderiv NativeCapProductModel NativeCapProductModel
      (fun b : CapSmoothFullDomain x d p =>
        (capFullLocalProductCover x d n p b : CapSmoothFullDomain x d p)) a) v) := by
  have hq : ContMDiffAt NativeCapProductModel NativeCapProductModel ∞
      (fun b : CapSmoothFullDomain x d p =>
        (capFullLocalProductCover x d n p b : CapSmoothFullDomain x d p)) a :=
    capFullLocalProductCover_smoothAt x d n p a ha
  have ht := (actualOriginalTube_ambient_smooth x d p
    (capFullLocalProductCover x d n p a)).mdifferentiableAt (by simp)
  have hc := ht.hasMFDerivAt.comp a (hq.mdifferentiableAt (by simp)).hasMFDerivAt
  have he : (actualFullChartProjectionAmbient x d n p) =ᶠ[𝓝 a]
      (fun b : CapSmoothFullDomain x d p =>
        (capLocalNativeTube x d p (capFullLocalProductCover x d n p b)).val) :=
    Filter.Eventually.of_forall (fun b => congrArg Subtype.val
      (capBranchedProjection_chart x d n p b))
  exact congrArg (fun L => L v) (hc.congr_of_eventuallyEq he).mfderiv

def actualFullChartProjectionLinear (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ)
    (p : CapSurface x) (a : CapSmoothFullDomain x d p) : E4 →ₗ[ℝ] E4 :=
  (mfderiv NativeCapProductModel (modelWithCornersSelf ℝ E4)
    (actualFullChartProjectionAmbient x d n p) a).toLinearMap.comp
      nativeCapModelCoordinates.symm.toLinearMap

theorem actualFullChartProjectionLinear_factor (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ)
    (p : CapSurface x) (a : CapSmoothFullDomain x d p) (ha : a.2.val ≠ 0) :
    actualFullChartProjectionLinear x d n p a =
    (actualTubeAmbientLinear x d p (capFullLocalProductCover x d n p a)).comp
      (nativeCapModelCoordinates.toLinearMap.comp
        ((mfderiv NativeCapProductModel NativeCapProductModel
          (fun b : CapSmoothFullDomain x d p =>
            (capFullLocalProductCover x d n p b : CapSmoothFullDomain x d p)) a).toLinearMap.comp
          nativeCapModelCoordinates.symm.toLinearMap)) := by
  apply LinearMap.ext
  intro v
  have h := actualFullChartProjection_tangent_chain x d n p a ha
    (nativeCapModelCoordinates.symm v)
  have hs := nativeCapModelCoordinates.symm_apply_apply
    ((mfderiv NativeCapProductModel NativeCapProductModel
      (fun b : CapSmoothFullDomain x d p =>
        (capFullLocalProductCover x d n p b : CapSmoothFullDomain x d p)) a)
          (nativeCapModelCoordinates.symm v))
  have hh := congrArg
    (fun w : E2 × E2 => (mfderiv NativeCapProductModel (modelWithCornersSelf ℝ E4)
      (fun b : CapSmoothFullDomain x d p => (capLocalNativeTube x d p b).val)
      (capFullLocalProductCover x d n p a : CapSmoothFullDomain x d p)) w) hs
  exact h.trans hh.symm

theorem actualFullChartProjection_det (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ)
    (p : CapSurface x) (a : CapSmoothFullDomain x d p) (ha : a.2.val ≠ 0) :
    (actualFullChartProjectionLinear x d n p a).det =
      actualTubeAmbientJacobian x d p (capFullLocalProductCover x d n p a) * (n : ℝ) := by
  rw [actualFullChartProjectionLinear_factor x d n p a ha,LinearMap.det_comp]
  have h := LinearMap.det_conj
    (mfderiv NativeCapProductModel NativeCapProductModel
      (fun b : CapSmoothFullDomain x d p =>
        (capFullLocalProductCover x d n p b : CapSmoothFullDomain x d p)) a).toLinearMap
    nativeCapModelCoordinates.toLinearEquiv
  exact congrArg
    (fun r => actualTubeAmbientJacobian x d p (capFullLocalProductCover x d n p a) * r)
    (h.trans (actualFullProductCover_tangent_det x d n p a ha))

/-- Canonical original-ball orientation pulled back by the SAME original
projection is positive after the actual covered-point calibration. -/
theorem actualFullChartProjection_calibrated_positive (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
    (p : CapSurface x) (a : CapSmoothFullDomain x d p) (ha : a.2.val ≠ 0) :
    0 < actualFilledChartCalibration x d n p a *
      (actualFullChartProjectionLinear x d n p a).det := by
  rw [actualFullChartProjection_det x d n p a ha,← mul_assoc]
  exact mul_pos (actualTubeAmbientCalibration_positive x d p
    (capFullLocalProductCover x d n p a)) (by exact_mod_cast hn)

#print axioms actualFullChartProjection_tangent_chain
#print axioms actualFullChartProjection_det
#print axioms actualFullChartProjection_calibrated_positive
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
