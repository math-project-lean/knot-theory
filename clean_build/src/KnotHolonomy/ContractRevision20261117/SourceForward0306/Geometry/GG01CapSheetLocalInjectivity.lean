import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01WholeBoxLeftInverse
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Function
open scoped Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SingularAnalysis NormalCone
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier SourceUnknotNormalCoordinates
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment SourceActualTwoCapGluing001 SourceActualIncomingAttachment001
open GG25Canonical GP01 GG13
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Completion.Geometry d.disk) (C : AdaptedNormalChart G)
open GG17 GG13CoverNative
open SourceNativeDiskWinding SourceNativeDiskRadial SourceNativeProductAngleCover SourceCapLocalNativeLift
variable (n : ℕ) (hn : 0<n)
open SourceActualSeifertCap SourceActualCapCyclicCover
open KnotHolonomy.Geometry.SeifertRadialPushIn (ClosedBall4)
open SourceCapBranchedTopology
theorem outgoingLocalCap (s : ActualOutgoingFilledSeam x d n)
    (hs : s.val.2∉range (capBranchInclusion x d n)) :
    ∃ U : Set (ActualOutgoingFilledSeam x d n), IsOpen U ∧ s∈U ∧ InjOn (fun q : ActualOutgoingFilledSeam x d n=>q.val.1) U := by
  obtain ⟨c,hc⟩ : ∃ c,capCoverInclusion x d n c=s.val.2 := by
    cases he : s.val.2 with
    | inl c => exact ⟨c,rfl⟩
    | inr p => exact False.elim (hs ⟨p,he.symm⟩)
  obtain ⟨e,hm,ep⟩ := (capCyclicCoverProjection_isCovering x d n).isLocalHomeomorph c
  let W := capCoverInclusion x d n '' e.source
  have ow : IsOpen W := (capCoverInclusion_isOpenEmbedding x d n).isOpenMap _ e.open_source
  let branch (q : ActualOutgoingFilledSeam x d n) := q.val.2
  have cb : Continuous branch := continuous_snd.comp continuous_subtype_val
  refine ⟨branch ⁻¹' W,ow.preimage cb,⟨c,hm,hc⟩,?_⟩
  rintro u ⟨v,hv,ev⟩ t ⟨w,hw,ew⟩ h
  have proj : capCyclicCoverProjection x d n v=capCyclicCoverProjection x d n w := by
    apply Subtype.ext; apply Subtype.ext
    change (capBranchedProjection x d n (capCoverInclusion x d n v)).val =
      (capBranchedProjection x d n (capCoverInclusion x d n w)).val
    rw [ev,ew]; exact u.property.trans ((congrArg (fun p=>(capAttachmentCapPoint x d p).val) h).trans t.property.symm)
  rw [ep] at proj
  have eq := e.injOn hv hw proj
  exact Subtype.ext (Prod.ext h (ev.symm.trans ((congrArg (capCoverInclusion x d n) eq).trans ew)))
include hn in
theorem incomingLocalCap (s : IncomingNativeFilledSeam x d n) (hs : s.val.2≠0) :
    ∃ U : Set (IncomingNativeFilledSeam x d n), IsOpen U ∧ s∈U ∧ InjOn (fun q : IncomingNativeFilledSeam x d n=>q.val.1) U := by
  let M := ‖unknotNormalReadout‖+1
  let c : puncturedNativeDisk M := ⟨s.val.2,hs,incomingNormal_bound x d n s⟩
  obtain ⟨e,hm,ep⟩ := (nativeDiskCover_isCoveringMap n hn M).isLocalHomeomorph c
  have od : IsOpen (puncturedNativeDisk M : Set E2) := isOpen_ne.preimage (f:=id) continuous_id |>.inter (continuous_norm.isOpen_preimage _ isOpen_Iio)
  let W := (Subtype.val : puncturedNativeDisk M→E2) '' e.source
  have ow : IsOpen W := od.isOpenEmbedding_subtypeVal.isOpenMap _ e.open_source
  let branch (q : IncomingNativeFilledSeam x d n) := q.val.2
  have cb : Continuous branch := continuous_snd.comp continuous_subtype_val
  refine ⟨branch ⁻¹' W,ow.preimage cb,⟨c,hm,rfl⟩,?_⟩
  rintro u ⟨v,hv,ev⟩ t ⟨w,hw,ew⟩ h
  have proj : nativeDiskCover n M v=nativeDiskCover n M w := by
    apply Subtype.ext
    change coverMap n v.val=coverMap n w.val; rw [ev,ew]
    exact u.property.trans ((congrArg (fun p=>unknotNormalReadout (incomingAttachmentCapPoint x d p).val) h).trans t.property.symm)
  rw [ep] at proj
  exact Subtype.ext (Prod.ext h (ev.symm.trans ((congrArg Subtype.val (e.injOn hv hw proj)).trans ew)))
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01.incomingLocalCap
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01.outgoingLocalCap
