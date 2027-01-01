import ActualIncoming767ActiveSaturation
import OriginalIncomingFiniteFibres
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects ASDAdjoint
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceUnknotNormalCoordinates
open KnotHolonomy.ContractRevision20261110
open SourceActualCapAttachment SourceActualIncomingUnknotCollar001 SourceActualIncomingAttachment001
open SourceActualIncomingBallNative001 SourceActualIncomingMetricDeck001 SourceNativeComplexCover
open KnotHolonomy.Dots.Development.ReferenceConnection (normalComplexCLM)
open KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
set_option allowUnsafeReducibility true in
attribute [local reducible] IncomingNativeFilledSeam

def incoming773LiftVector (z : IncomingNativeFilledSeam x d n) : E4 :=
  incomingPlaneProjection (incomingAttachmentCapPoint x d z.val.1).val +
    incomingNormalEmbedding (normalComplexCLM z.val.2)

theorem incoming773LiftVector_plane (z : IncomingNativeFilledSeam x d n) :
    incomingPlaneProjection (incoming773LiftVector x d n z)=
      incomingPlaneProjection (incomingAttachmentCapPoint x d z.val.1).val := by
  simp only [incoming773LiftVector,map_add,incomingPlaneProjection_idempotent,
    incomingPlaneProjection_embedding,add_zero]

theorem incoming773LiftVector_normal (z : IncomingNativeFilledSeam x d n) :
    incomingNormalCoordinate (incoming773LiftVector x d n z)=normalComplexCLM z.val.2 := by
  simp only [incoming773LiftVector,map_add,incomingNormalCoordinate_plane,
    incomingNormalCoordinate_embedding,zero_add]

theorem incoming773LiftVector_projection (z : IncomingNativeFilledSeam x d n) :
    incomingNativeCover n (incoming773LiftVector x d n z)=(incomingAttachmentCapPoint x d z.val.1).val := by
  rw [incomingNativeCover,incoming773LiftVector_plane,incoming773LiftVector_normal]
  have eq : nativeComplexCover n (normalComplexCLM z.val.2)=
      incomingNormalCoordinate (incomingAttachmentCapPoint x d z.val.1).val := by
    change normalComplexCLM (coverMap n (Complex.orthonormalBasisOneI.repr (normalComplexCLM z.val.2)))=_
    have repr (v : E2) : Complex.orthonormalBasisOneI.repr (normalComplexCLM v)=v := by
      change Complex.orthonormalBasisOneI.repr (Complex.orthonormalBasisOneI.repr.symm v)=v
      exact Complex.orthonormalBasisOneI.repr.apply_symm_apply v
    rw [repr,z.property]
    rfl
  rw [eq,incomingPlane_normal_split]

def incoming773LiftPoint (z : IncomingNativeFilledSeam x d n) : incomingCapBall :=
  ⟨incoming773LiftVector x d n z,by
    have eq := incomingNativeCover_norm n (incoming773LiftVector x d n z)
    rw [incoming773LiftVector_projection] at eq
    have h := (incomingAttachmentCapPoint x d z.val.1).property
    change (incomingAttachmentCapPoint x d z.val.1).val∈Metric.ball (0:E4) 1 at h
    change incoming773LiftVector x d n z∈Metric.ball (0:E4) 1
    simpa only [Metric.mem_ball,dist_zero_right,←eq] using h⟩

theorem incoming773LiftPoint_projection (z : IncomingNativeFilledSeam x d n) :
    incomingNativeBallMap n (incoming773LiftPoint x d n z)=incomingAttachmentCapPoint x d z.val.1 :=
  Subtype.ext (incoming773LiftVector_projection x d n z)
#print axioms incoming773LiftVector_projection
#print axioms incoming773LiftPoint_projection
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01
