import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01ActualProductCoverJacobian
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
open Set Function Topology Filter
open scoped ContDiff Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109
open SourceActualCapNormalCharts SourceActualCapLocalNativeTube SourceCapNativeTubeDiffeomorph
open SourceCapHalfspaceModel

/-- The SAME full native tube, including its zero-normal section, has an
actual invertible tangent map. This is NOT the branched projection q_n and
asserts no derivative of q_n on its axis. -/
def actualOriginalTubeTangentEquiv (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (p : CapSurface x)
    (a : CapSmoothFullDomain x d p) :
    TangentSpace NativeCapProductModel a ≃L[ℝ]
      TangentSpace (modelWithCornersEuclideanHalfSpace 4)
        (capLocalNativeTubeDiffeomorph x d p a) :=
  (capLocalNativeTubeDiffeomorph x d p).mfderivToContinuousLinearEquiv (by simp) a

theorem actualOriginalTubeTangentEquiv_readback (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (p : CapSurface x)
    (a : CapSmoothFullDomain x d p) :
    (actualOriginalTubeTangentEquiv x d p a).toContinuousLinearMap =
      mfderiv NativeCapProductModel (modelWithCornersEuclideanHalfSpace 4)
        (capLocalNativeTubeDiffeomorph x d p) a :=
  (capLocalNativeTubeDiffeomorph x d p).mfderivToContinuousLinearEquiv_coe (by simp)

theorem actualOriginalTubeTangent_invertible (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (p : CapSurface x)
    (a : CapSmoothFullDomain x d p) :
    (mfderiv NativeCapProductModel (modelWithCornersEuclideanHalfSpace 4)
      (capLocalNativeTubeDiffeomorph x d p) a).IsInvertible :=
  (capLocalNativeTubeDiffeomorph x d p).isInvertible_mfderiv (by simp)

/-- Exact original map identity, preserving the actual underlying point. -/
theorem actualOriginalTube_map_readback (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (p : CapSurface x)
    (a : CapSmoothFullDomain x d p) :
    (capLocalNativeTubeDiffeomorph x d p a).val = capLocalNativeTube x d p a := rfl

#print axioms actualOriginalTubeTangentEquiv
#print axioms actualOriginalTubeTangentEquiv_readback
#print axioms actualOriginalTubeTangent_invertible
#print axioms actualOriginalTube_map_readback
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
