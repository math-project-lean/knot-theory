import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01ActualOpenSubtypeDerivative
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
open SourceCapFilledChartedSpace

theorem actualFullModelEmbedding_tangent_bijective (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (p : CapSurface x)
    (a : CapSmoothFullDomain x d p) :
    Bijective (mfderiv NativeCapProductModel (modelWithCornersEuclideanHalfSpace 4)
      (fun b : CapSmoothFullDomain x d p => capFullModelEmbedding x d p b) a) := by
  let D := capFullModelDiffeomorph x d p
  let I := modelWithCornersEuclideanHalfSpace 4
  have hi : ContMDiff I I ∞
      (Subtype.val : capFullModelImage x d p → EuclideanHalfSpace 4) := contMDiff_subtype_val
  have hc := ((hi (D a)).mdifferentiableAt (by simp)).hasMFDerivAt.comp a
    ((D.contMDiff a).mdifferentiableAt (by simp)).hasMFDerivAt
  have hpoint : ∀ v : E2 × E2,
      (mfderiv NativeCapProductModel I
        (fun b : CapSmoothFullDomain x d p => capFullModelEmbedding x d p b) a) v =
      (mfderiv NativeCapProductModel I D a) v := by
    intro v
    have hchain := congrArg (fun L => L v) hc.mfderiv
    have hinc := congrArg (fun L => L ((mfderiv NativeCapProductModel I D a) v))
      (openSubtype_mfderiv_identity I (capFullModelImage x d p) (D a))
    exact hchain.trans hinc
  have hd := D.isInvertible_mfderiv (by simp) (x := a)
  constructor
  · intro u v huv
    apply hd.injective
    exact (hpoint u).symm.trans (huv.trans (hpoint v))
  · intro w
    obtain ⟨v,hv⟩ := hd.surjective w
    exact ⟨v,(hpoint v).trans hv⟩

def actualFullModelLinear (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (p : CapSurface x)
    (a : CapSmoothFullDomain x d p) : E4 →ₗ[ℝ] E4 :=
  (mfderiv NativeCapProductModel (modelWithCornersEuclideanHalfSpace 4)
    (fun b : CapSmoothFullDomain x d p => capFullModelEmbedding x d p b) a).toLinearMap.comp
      nativeCapModelCoordinates.symm.toLinearMap

theorem actualFullModelLinear_bijective (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (p : CapSurface x)
    (a : CapSmoothFullDomain x d p) : Bijective (actualFullModelLinear x d p a) :=
  (actualFullModelEmbedding_tangent_bijective x d p a).comp nativeCapModelCoordinates.symm.bijective

theorem actualFullModelJacobian_ne_zero (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (p : CapSurface x)
    (a : CapSmoothFullDomain x d p) : (actualFullModelLinear x d p a).det ≠ 0 := by
  let L := actualFullModelLinear x d p a
  let e := LinearEquiv.ofBijective L (actualFullModelLinear_bijective x d p a)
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

#print axioms actualFullModelEmbedding_tangent_bijective
#print axioms actualFullModelJacobian_ne_zero
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
