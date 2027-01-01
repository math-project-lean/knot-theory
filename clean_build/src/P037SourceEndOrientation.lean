import KnotHolonomy.ContractRevision20261020.NativeProductEndSmoothOneForm
import KnotHolonomy.ContractRevision20261110.SourceOriginalAxisAmbientOrientation
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP01IncomingAmbientFullOrientation
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01ActualOpenSubtypeDerivative

/-! Read the original SOURCE orientation on the derivative of the actual
native product-end map. Both open-subtype inclusions retain their literal
identity derivative; the physical outgoing and incoming signs follow from
the accepted original ambient orientation. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 900000
open Set Function Filter Topology Manifold
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P037SourceOrientation
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SphereIntegration (sphereAmbientTangent)
open KnotHolonomy.FullContracts20261013 ASDGeometry
open KnotHolonomy.ContractRevision20261020.NativeProductEndSmoothOneForm
open KnotHolonomy.ContractRevision20261109.SourceActualCapSphereRegularity
open KnotHolonomy.ContractRevision20261110.SourceOriginalAxisAmbientOrientation

variable {K : Representative} {disk : ImmersedDisk K} (G : Completion.Geometry disk)

theorem inclusionInverse_identity (q : Complement G) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    inclusionDerivativeInverse G q = ContinuousLinearMap.id ℝ E4 := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  have hi : mfderiv (𝓡 4) (𝓡 4)
      (Subtype.val : G.complementOpen → Completion.Ambient disk) q =
        ContinuousLinearMap.id ℝ E4 := GC01.openSubtype_mfderiv_identity (𝓡 4) G.complementOpen q
  exact (congrArg (fun T : E4 →L[ℝ] E4 => T.inverse) hi).trans ContinuousLinearMap.inverse_id

theorem nativeProductEndPoint_tangent (side : Bool)
    (p : KnotHolonomy.Family.KnotComplement.Complement (endKnot (K := K) side) × Completion.PositiveTime)
    (v : EuclideanSpace ℝ (Fin 3) × ℝ) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    mfderiv Completion.ambientEndModel (𝓡 4) (nativeProductEndPoint G side) p v =
      mfderiv SphereTimeModel (𝓡 4) (openEndMap (d := disk) side) (p.1.val,p.2) v := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  rw [nativeProductEndPoint_mfderiv,GC01.openSubtype_mfderiv_identity]
  unfold endVector
  rw [inclusionInverse_identity]
  rfl

theorem nativeProductEndPoint_orientationFrame (side : Bool)
    (p : KnotHolonomy.Family.KnotComplement.Complement (endKnot (K := K) side) × Completion.PositiveTime)
    (v : Fin 4 → EuclideanSpace ℝ (Fin 3) × ℝ) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    orientationForm G (nativeProductEndPoint G side p)
      (fun j => mfderiv Completion.ambientEndModel (𝓡 4)
        (nativeProductEndPoint G side) p (v j)) =
    G.ambientOrientation.topForm (openEndMap (d := disk) side (p.1.val,p.2))
      (fun j => mfderiv SphereTimeModel (𝓡 4)
        (openEndMap (d := disk) side) (p.1.val,p.2) (v j)) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  change (G.ambientOrientation.topForm (openEndMap (d := disk) side (p.1.val,p.2)))
    (fun j => mfderiv (𝓡 4) (𝓡 4) (Subtype.val : Complement G → Completion.Ambient disk)
      (nativeProductEndPoint G side p)
      (mfderiv Completion.ambientEndModel (𝓡 4) (nativeProductEndPoint G side) p (v j))) = _
  simp_rw [GC01.openSubtype_mfderiv_identity]
  change (G.ambientOrientation.topForm (openEndMap (d := disk) side (p.1.val,p.2)))
    (fun j => mfderiv Completion.ambientEndModel (𝓡 4) (nativeProductEndPoint G side) p (v j)) = _
  exact congrArg (G.ambientOrientation.topForm (openEndMap (d := disk) side (p.1.val,p.2)))
    (funext (fun j => nativeProductEndPoint_tangent G side p (v j)))

theorem outgoing_timeFirst_positive
    (p : KnotHolonomy.Family.KnotComplement.Complement (endKnot (K := K) true) × Completion.PositiveTime)
    (v : Fin 3 → EuclideanSpace ℝ (Fin 3))
    (hv : 0 < physicalFourVolume (Fin.cons p.1.val.val (fun j => sphereAmbientTangent p.1.val (v j)))) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    0 < orientationForm G (nativeProductEndPoint G true p)
      (fun j => mfderiv Completion.ambientEndModel (𝓡 4)
        (nativeProductEndPoint G true) p (originalSphereTimeFrame v j)) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  rw [nativeProductEndPoint_orientationFrame]
  exact originalOutgoingAmbient_frame_positive disk G p.1.val v hv p.2

theorem incoming_timeFirst_negative
    (p : KnotHolonomy.Family.KnotComplement.Complement (endKnot (K := K) false) × Completion.PositiveTime)
    (v : Fin 3 → EuclideanSpace ℝ (Fin 3))
    (hv : 0 < physicalFourVolume (Fin.cons p.1.val.val (fun j => sphereAmbientTangent p.1.val (v j)))) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    orientationForm G (nativeProductEndPoint G false p)
      (fun j => mfderiv Completion.ambientEndModel (𝓡 4)
        (nativeProductEndPoint G false) p (originalSphereTimeFrame v j)) < 0 := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  rw [nativeProductEndPoint_orientationFrame]
  exact Geometry.GP01.originalIncomingAmbient_frame_negative disk G p.1.val v hv p.2

#print axioms nativeProductEndPoint_orientationFrame
#print axioms outgoing_timeFirst_positive
#print axioms incoming_timeFirst_negative
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P037SourceOrientation
