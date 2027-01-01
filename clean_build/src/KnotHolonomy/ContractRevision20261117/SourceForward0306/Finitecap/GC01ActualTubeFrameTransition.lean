import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01ActualTubeCalibration
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
open Set Function Topology Filter
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109
open SourceActualCapNormalCharts SourceActualCapLocalNativeTube SourceCapNativeTubeDiffeomorph

def actualTubeAmbientEquiv (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (p : CapSurface x)
    (a : CapSmoothFullDomain x d p) : E4 ≃ₗ[ℝ] E4 :=
  LinearEquiv.ofBijective (actualTubeAmbientLinear x d p a)
    (actualTubeAmbientLinear_bijective x d p a)

/-- Canonical ambient comparison of the two ACTUAL tube tangent frames.
The later nonlinear chart-transition readback remains a separate obligation. -/
def actualTubeFrameTransition (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (p q : CapSurface x)
    (a : CapSmoothFullDomain x d p) (b : CapSmoothFullDomain x d q) : E4 →ₗ[ℝ] E4 :=
  (actualTubeAmbientEquiv x d q b).symm.toLinearMap.comp
    (actualTubeAmbientLinear x d p a)

theorem actualTubeFrameTransition_readback (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (p q : CapSurface x)
    (a : CapSmoothFullDomain x d p) (b : CapSmoothFullDomain x d q) :
    (actualTubeAmbientLinear x d q b).comp (actualTubeFrameTransition x d p q a b) =
      actualTubeAmbientLinear x d p a := by
  apply LinearMap.ext
  intro v
  exact (actualTubeAmbientEquiv x d q b).apply_symm_apply
    (actualTubeAmbientLinear x d p a v)

theorem actualTubeFrameTransition_det (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (p q : CapSurface x)
    (a : CapSmoothFullDomain x d p) (b : CapSmoothFullDomain x d q) :
    (actualTubeFrameTransition x d p q a b).det * actualTubeAmbientJacobian x d q b =
      actualTubeAmbientJacobian x d p a := by
  have h := congrArg LinearMap.det (actualTubeFrameTransition_readback x d p q a b)
  rw [LinearMap.det_comp] at h
  change _ * (actualTubeAmbientLinear x d q b).det = _
  rw [mul_comm]
  exact h

theorem actualTubeFrameTransition_calibrated_positive (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (p q : CapSurface x)
    (a : CapSmoothFullDomain x d p) (b : CapSmoothFullDomain x d q) :
    0 < actualTubeAmbientCalibration x d p a *
      (actualTubeFrameTransition x d p q a b).det * actualTubeAmbientCalibration x d q b :=
  calibrated_transition_positive _ _ _
    (actualTubeAmbientJacobian_ne_zero x d q b)
    (actualTubeAmbientJacobian_ne_zero x d p a)
    (actualTubeFrameTransition_det x d p q a b)

#print axioms actualTubeFrameTransition_readback
#print axioms actualTubeFrameTransition_det
#print axioms actualTubeFrameTransition_calibrated_positive
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
