import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01ActualTubeCalibrationDescent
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
open SourceCapNativeTubeDiffeomorph SourceCapHalfspaceModel

/-- FIXED tangent trivializations around a specified original tube point.
This is deliberately not raw chartAt-dependent mfderiv coefficients. -/
def actualFixedTubeDerivative (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x)
    (z₀ z : capSmoothNativeSource x d) : (E2 × E2) →L[ℝ] E4 :=
  inTangentCoordinates NativeCapProductModel (modelWithCornersSelf ℝ E4)
    (fun z : capSmoothNativeSource x d => z) (actualGlobalTubeAmbient x d)
    (fun z => mfderiv NativeCapProductModel (modelWithCornersSelf ℝ E4)
      (actualGlobalTubeAmbient x d) z) z₀ z

theorem actualFixedTubeDerivative_C1 (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x)
    (z₀ : capSmoothNativeSource x d) :
    ContMDiffAt NativeCapProductModel
      (modelWithCornersSelf ℝ ((E2 × E2) →L[ℝ] E4)) 1
      (actualFixedTubeDerivative x d z₀) z₀ := by
  let f : capSmoothNativeSource x d → capSmoothNativeSource x d → E4 :=
    fun _ z => actualGlobalTubeAmbient x d z
  have hf : ContMDiffAt (NativeCapProductModel.prod NativeCapProductModel)
      (modelWithCornersSelf ℝ E4) ∞ (Function.uncurry f) (z₀,z₀) :=
    ((actualGlobalTubeAmbient_smooth x d).comp contMDiff_snd) (z₀,z₀)
  exact ContMDiffAt.mfderiv (m := 1) (n := ∞) f
    (fun z : capSmoothNativeSource x d => z) hf contMDiffAt_id (by simp)

def actualFixedTubeJacobian (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x)
    (z₀ z : capSmoothNativeSource x d) : ℝ :=
  ((actualFixedTubeDerivative x d z₀ z).comp
    nativeCapModelCoordinates.symm.toContinuousLinearMap).det

theorem actualFixedTubeJacobian_continuousAt (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x)
    (z₀ : capSmoothNativeSource x d) :
    ContinuousAt (actualFixedTubeJacobian x d z₀) z₀ := by
  have hc := (actualFixedTubeDerivative_C1 x d z₀).continuousAt
  exact ContinuousLinearMap.continuous_det.continuousAt.comp
    (hc.clm_comp continuousAt_const)

#print axioms actualFixedTubeDerivative_C1
#print axioms actualFixedTubeJacobian_continuousAt
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
