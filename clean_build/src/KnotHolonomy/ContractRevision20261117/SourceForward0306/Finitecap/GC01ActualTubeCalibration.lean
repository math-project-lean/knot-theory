import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01ActualTubeAmbientTangent
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
open Set Function Topology Filter
open scoped ContDiff Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109
open SourceActualCapNormalCharts SourceActualCapLocalNativeTube SourceCapNativeTubeDiffeomorph
open SourceCapHalfspaceModel

def actualTubeAmbientLinear (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (p : CapSurface x)
    (a : CapSmoothFullDomain x d p) : E4 →ₗ[ℝ] E4 :=
  (mfderiv NativeCapProductModel (modelWithCornersSelf ℝ E4)
    (fun b : CapSmoothFullDomain x d p => (capLocalNativeTube x d p b).val) a).toLinearMap.comp
      nativeCapModelCoordinates.symm.toLinearMap

theorem actualTubeAmbientLinear_bijective (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (p : CapSurface x)
    (a : CapSmoothFullDomain x d p) : Bijective (actualTubeAmbientLinear x d p a) :=
  (actualOriginalTube_ambient_tangent_bijective x d p a).comp
    nativeCapModelCoordinates.symm.bijective

def actualTubeAmbientJacobian (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (p : CapSurface x)
    (a : CapSmoothFullDomain x d p) : ℝ := (actualTubeAmbientLinear x d p a).det

theorem actualTubeAmbientJacobian_ne_zero (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (p : CapSurface x)
    (a : CapSmoothFullDomain x d p) : actualTubeAmbientJacobian x d p a ≠ 0 := by
  let L := actualTubeAmbientLinear x d p a
  let e := LinearEquiv.ofBijective L (actualTubeAmbientLinear_bijective x d p a)
  have he : e.symm.toLinearMap.comp L = LinearMap.id := by
    apply LinearMap.ext
    intro v
    exact e.symm_apply_apply v
  have h := congrArg LinearMap.det he
  rw [LinearMap.det_comp,LinearMap.det_id] at h
  intro hz
  change L.det = 0 at hz
  rw [hz,mul_zero] at h
  exact zero_ne_one h

/-- The sign is computed from the SAME full tube Jacobian. No tube is
assumed positive and this pointwise tangent statement does not claim that
chartAt-dependent coordinate derivatives form a globally continuous function. -/
def actualTubeAmbientCalibration (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (p : CapSurface x)
    (a : CapSmoothFullDomain x d p) : ℝ :=
  jacobianCalibration (actualTubeAmbientJacobian x d p a)

theorem actualTubeAmbientCalibration_positive (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (p : CapSurface x)
    (a : CapSmoothFullDomain x d p) :
    0 < actualTubeAmbientCalibration x d p a * actualTubeAmbientJacobian x d p a :=
  jacobianCalibration_mul_pos _ (actualTubeAmbientJacobian_ne_zero x d p a)

#print axioms actualTubeAmbientLinear_bijective
#print axioms actualTubeAmbientJacobian_ne_zero
#print axioms actualTubeAmbientCalibration_positive
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
