import Incoming773NativePoint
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


theorem incoming773LiftPoint_normal (z : IncomingNativeFilledSeam x d n) :
    incomingNormalCoordinate (incoming773LiftPoint x d n z).val=normalComplexCLM z.val.2 :=
  incoming773LiftVector_normal x d n z

theorem incoming773LiftPoint_injective : Injective (incoming773LiftPoint x d n) := by
  intro z w eq
  have base := congrArg (incomingNativeBallMap n) eq
  rw [incoming773LiftPoint_projection,incoming773LiftPoint_projection] at base
  have par := (incomingAttachmentCapPoint_isOpenEmbedding x d).injective base
  have norm := congrArg (fun p : incomingCapBall=>incomingNormalCoordinate p.val) eq
  rw [incoming773LiftPoint_normal,incoming773LiftPoint_normal] at norm
  have root : z.val.2=w.val.2 := Complex.orthonormalBasisOneI.repr.symm.injective norm
  exact Subtype.ext (Prod.ext par root)

theorem incoming773_lift_full_fibre (z : IncomingNativeFilledSeam x d n) (b : incomingCapBall)
    (eq : incomingNativeBallMap n b=incomingAttachmentCapPoint x d z.val.1) :
    ∃ w : IncomingNativeFilledSeam x d n,w.val.1=z.val.1 ∧ incoming773LiftPoint x d n w=b := by
  have point : incomingNativeCover n b.val=(incomingAttachmentCapPoint x d z.val.1).val := congrArg Subtype.val eq
  let v := Complex.orthonormalBasisOneI.repr (incomingNormalCoordinate b.val)
  have cov : coverMap n v=unknotNormalReadout (incomingAttachmentCapPoint x d z.val.1).val := by
    apply Complex.orthonormalBasisOneI.repr.symm.injective
    have h := congrArg incomingNormalCoordinate point
    rw [incomingNativeCover_normal] at h
    exact h
  let w : IncomingNativeFilledSeam x d n := ⟨(z.val.1,v),cov⟩
  refine ⟨w,rfl,Subtype.ext ?_⟩
  have plane := congrArg incomingPlaneProjection point
  rw [incomingNativeCover_plane] at plane
  change incomingPlaneProjection (incomingAttachmentCapPoint x d z.val.1).val +
    incomingNormalEmbedding (normalComplexCLM v)=b.val
  rw [←plane]
  have vc : normalComplexCLM v=incomingNormalCoordinate b.val :=
    Complex.orthonormalBasisOneI.repr.symm_apply_apply _
  rw [vc,incomingPlane_normal_split]
#print axioms incoming773LiftPoint_injective
#print axioms incoming773_lift_full_fibre
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01
