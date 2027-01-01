import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01ActualTubeTangent
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01ActualBallOpenTangent
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
open Set Function Topology Filter
open scoped ContDiff Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Geometry.SeifertRadialPushIn (ClosedBall4)
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109
open SourceActualCapNormalCharts SourceActualCapLocalNativeTube SourceCapNativeTubeDiffeomorph
open SourceCapHalfspaceModel

theorem actualOriginalTube_ambient_smooth (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (p : CapSurface x) :
    ContMDiff NativeCapProductModel (modelWithCornersSelf ℝ E4) ∞
      (fun a : CapSmoothFullDomain x d p => (capLocalNativeTube x d p a).val) :=
  actualBall_inclusion_smooth.comp (capLocalNativeTube_smooth x d p)

/-- The full tube, not the branched projection, has a bijective derivative
into the ORIGINAL ordered ambient ball coordinates, including its zero section. -/
theorem actualOriginalTube_ambient_tangent_bijective (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (p : CapSurface x)
    (a : CapSmoothFullDomain x d p) :
    Bijective (mfderiv NativeCapProductModel (modelWithCornersSelf ℝ E4)
      (fun b : CapSmoothFullDomain x d p => (capLocalNativeTube x d p b).val) a) := by
  let I := modelWithCornersEuclideanHalfSpace 4
  let J := modelWithCornersSelf ℝ E4
  let U := capSmoothLocalTubeImage x d p
  let D := capLocalNativeTubeDiffeomorph x d p
  have hd := (D.contMDiff a).mdifferentiableAt (by simp)
  have hi : ContMDiff I I ∞ (Subtype.val : U → ClosedBall4) := contMDiff_subtype_val
  have hmid := ((hi (D a)).mdifferentiableAt (by simp)).hasMFDerivAt.comp a hd.hasMFDerivAt
  have hc := ((actualBall_inclusion_smooth (D a).val).mdifferentiableAt
    (by simp)).hasMFDerivAt.comp a hmid
  have he : mfderiv NativeCapProductModel J
      (fun b : CapSmoothFullDomain x d p => (capLocalNativeTube x d p b).val) a =
      (mfderiv I J (Subtype.val : ClosedBall4 → E4) (D a).val).comp
        ((mfderiv I I (Subtype.val : U → ClosedBall4) (D a)).comp
          (mfderiv NativeCapProductModel I D a)) := hc.mfderiv
  rw [he]
  have h1 := actualBall_inclusion_tangent_bijective (D a).val
  have h2 := actualBall_openSubtype_tangent_bijective U (D a)
  have h3 := actualOriginalTubeTangent_invertible x d p a
  exact ⟨h1.injective.comp (h2.injective.comp h3.injective),
    h1.surjective.comp (h2.surjective.comp h3.surjective)⟩

#print axioms actualOriginalTube_ambient_smooth
#print axioms actualOriginalTube_ambient_tangent_bijective
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
