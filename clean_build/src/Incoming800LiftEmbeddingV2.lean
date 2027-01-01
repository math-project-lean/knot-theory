import Incoming787LiftContinuity
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology
open scoped Topology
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



open SourceActualTwoCapComplement SourceActualIncomingNativeCapGauge001

open SourceActualIncomingAttachmentSmooth001
set_option warn.classDefReducibility false in
attribute [local instance] incomingNativeSeamTopology

theorem incoming800LiftPoint_range :
    range (incoming773LiftPoint x d n)=incomingNativeBallMap n ⁻¹' range (incomingAttachmentCapPoint x d) := by
  ext b
  constructor
  · rintro ⟨z,rfl⟩
    exact ⟨z.val.1,(incoming773LiftPoint_projection x d n z).symm⟩
  · rintro ⟨t,ht⟩
    have point : incomingNativeCover n b.val=(incomingAttachmentCapPoint x d t).val := congrArg Subtype.val ht.symm
    let v := Complex.orthonormalBasisOneI.repr (incomingNormalCoordinate b.val)
    have cov : coverMap n v=unknotNormalReadout (incomingAttachmentCapPoint x d t).val := by
      apply Complex.orthonormalBasisOneI.repr.symm.injective
      have h := congrArg incomingNormalCoordinate point
      rw [incomingNativeCover_normal] at h
      exact h
    let w : IncomingNativeFilledSeam x d n := ⟨(t,v),cov⟩
    refine ⟨w,Subtype.ext ?_⟩
    have plane := congrArg incomingPlaneProjection point
    rw [incomingNativeCover_plane] at plane
    change incomingPlaneProjection (incomingAttachmentCapPoint x d t).val +
      incomingNormalEmbedding (normalComplexCLM v)=b.val
    rw [←plane]
    have vc : normalComplexCLM v=incomingNormalCoordinate b.val :=
      Complex.orthonormalBasisOneI.repr.symm_apply_apply _
    rw [vc,incomingPlane_normal_split]

theorem incoming800LiftPoint_openEmbedding : IsOpenEmbedding (incoming773LiftPoint x d n) := by
  let f := incoming773LiftPoint x d n
  let e : IncomingNativeFilledSeam x d n ≃ range f := Equiv.ofInjective f (incoming773LiftPoint_injective x d n)
  have ec (v : range f) : incoming773LiftPoint x d n (e.symm v)=v.val :=
    congrArg Subtype.val (e.apply_symm_apply v)
  have cp : Continuous (fun v : range f=>(e.symm v).val.1) := by
    apply (incomingAttachmentCapPoint_isOpenEmbedding x d).isEmbedding.isInducing.continuous_iff.mpr
    have eq : (incomingAttachmentCapPoint x d ∘ (fun v : range f=>(e.symm v).val.1))=
        (incomingNativeBallMap n ∘ Subtype.val) := by
      funext v
      exact (incoming773LiftPoint_projection x d n (e.symm v)).symm.trans (congrArg (incomingNativeBallMap n) (ec v))
    rw [eq]
    exact (incomingNativeBallMap n).continuous.comp continuous_subtype_val
  have en (v : range f) : (e.symm v).val.2=Complex.orthonormalBasisOneI.repr (incomingNormalCoordinate v.val.val) := by
    apply Complex.orthonormalBasisOneI.repr.symm.injective
    change normalComplexCLM (e.symm v).val.2=_
    rw [←incoming773LiftPoint_normal,ec v]
    exact (Complex.orthonormalBasisOneI.repr.symm_apply_apply _).symm
  have cn : Continuous (fun v : range f=>(e.symm v).val.2) :=
    (Complex.orthonormalBasisOneI.repr.continuous.comp (incomingNormalCoordinate.continuous.comp
      (continuous_subtype_val.comp continuous_subtype_val))).congr (fun v=>(en v).symm)
  have ci : Continuous e.symm := (cp.prodMk cn).subtype_mk _
  let H : IncomingNativeFilledSeam x d n ≃ₜ range f :=
    { e with continuous_toFun := (incoming787LiftPoint_continuous x d n).subtype_mk _
             continuous_invFun := ci }
  have op : IsOpen (range f) := by
    rw [show f=incoming773LiftPoint x d n from rfl,incoming800LiftPoint_range]
    exact (incomingAttachmentCapPoint_isOpenEmbedding x d).isOpen_range.preimage (incomingNativeBallMap n).continuous
  exact op.isOpenEmbedding_subtypeVal.comp H.isOpenEmbedding

#print axioms incoming800LiftPoint_openEmbedding
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01
