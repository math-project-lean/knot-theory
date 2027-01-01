import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01IncomingOneInverse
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
include hn in
theorem actualIncomingInverseOnOpenCap (a : axisPlane) (ha : a.val∈C.chart.source)
    (hp : C.chart a.val∈range (originalCollarAmbient x d G false)) :
    ∃ r : ℝ, 0<r ∧ ∃ U : Set (IncomingNativeFilledSeam x d n), IsOpen U ∧
      ∃ E : (Metric.ball a r × puncturedNativeDisk r) ≃ₜ U,
      (∀ q,(E q).val.val.2≠0 ∧ origPunctPos q∈OffAxisSource (G:=G) n C ∧
        originalCollarAmbient x d G false (E q).val.val.1=uniformizingMap G n C (origPunctPos q)) ∧
      ∀ y : U, uniformizingMap G n C (origPunctPos (E.symm y))=originalCollarAmbient x d G false y.val.val.1 := by
  obtain ⟨r,hr,m,side,post,emb⟩ := actualIncomingOpenEmbedding x d G C n hn a ha hp
  choose f eq using side
  have ce : ((Sum.inr : IncomingNativeFilledSeam x d n → EitherFilled x d n) ∘ f)=m := funext (fun q=>(eq q).symm)
  have fe : Topology.IsOpenEmbedding f := Topology.IsOpenEmbedding.of_comp f Topology.IsOpenEmbedding.inr (ce ▸ emb)
  let U := range f
  let A := fe.isEmbedding.toHomeomorph
  refine ⟨r,hr,U,fe.isOpen_range,A,?_,?_⟩
  · intro q
    have h := post q
    have n0 := join_normproj (q.1.val,q.2.val)
    have hp : normalProjection (origPunctPos q)≠0 := fun e=>q.2.property.1 (n0.symm.trans e)
    have hd : origPunctPos q∈OffAxisSource (G:=G) n C := by rw [GG13.actualOffAxisSource_eq]; exact ⟨h.1,hp⟩
    let m' : MatchedFull x d n G C := ⟨(m q,origPunctPos q),h⟩
    have off : ¬eitherBranch x d n (m q) := fun w=>hp ((matchedBranch x d n G C m').mp w)
    rw [eq q] at off
    have ee := h.2; rw [eq q] at ee
    exact ⟨off,hd,ee.symm⟩
  · intro y
    have e := (post (A.symm y)).2
    rw [eq _] at e
    change uniformizingMap G n C (origPunctPos (A.symm y))=originalCollarAmbient x d G false (f (A.symm y)).val.1 at e
    exact e.trans (congrArg (fun s : IncomingNativeFilledSeam x d n=>originalCollarAmbient x d G false s.val.1) (congrArg Subtype.val (A.apply_symm_apply y)))
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01.actualIncomingInverseOnOpenCap
