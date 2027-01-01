import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01CapSheetLocalInjectivity
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25NativeNestedBoxes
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
theorem collarBase_localInj (y : EitherFilled x d n) (h : ¬eitherBranch x d n y) :
    ∃ V : Set (EitherFilled x d n), IsOpen V ∧ y∈V ∧ InjOn (collarBase x d n G) V := by
  cases y with
  | inl s =>
    obtain ⟨U,o,hs,inj⟩ := outgoingLocalCap x d n s h
    refine ⟨Sum.inl '' U,Topology.IsOpenEmbedding.inl.isOpenMap _ o,⟨s,hs,rfl⟩,?_⟩
    rintro _ ⟨u,hu,rfl⟩ _ ⟨w,hw,rfl⟩ eq
    exact congrArg Sum.inl (inj hu hw ((originalCollar_embedding x d G true).injective eq))
  | inr s =>
    obtain ⟨U,o,hs,inj⟩ := incomingLocalCap x d n hn s h
    refine ⟨Sum.inr '' U,Topology.IsOpenEmbedding.inr.isOpenMap _ o,⟨s,hs,rfl⟩,?_⟩
    rintro _ ⟨u,hu,rfl⟩ _ ⟨w,hw,rfl⟩ eq
    exact congrArg Sum.inr (inj hu hw ((originalCollar_embedding x d G false).injective eq))
theorem punctBoxPos_open (a : axisPlane) (R : ℝ) : Topology.IsOpenEmbedding (origPunctPos (a:=a) (R:=R)) := by
  let e : (axisPlane × E2) ≃ₜ Model 4 := {
    toFun := axisBoxJoin
    invFun := boxSplit
    left_inv := boxSplit_join
    right_inv := boxJoin_split
    continuous_toFun := (continuous_subtype_val.comp continuous_fst).add (normalInclusion.continuous.comp continuous_snd)
    continuous_invFun := boxSplit_cont }
  have od : IsOpen (puncturedNativeDisk R : Set E2) := isOpen_ne.preimage (f:=id) continuous_id |>.inter (continuous_norm.isOpen_preimage _ isOpen_Iio)
  exact e.isOpenEmbedding.comp (Metric.isOpen_ball.isOpenEmbedding_subtypeVal.prodMap od.isOpenEmbedding_subtypeVal)
include hn in
theorem reciprocalGerm_at_posted (a : axisPlane) (R : ℝ)
    (m : C(Metric.ball a R × puncturedNativeDisk R,EitherFilled x d n)) (hm : punctAxisPosting x d G C n m)
    (q : Metric.ball a R × puncturedNativeDisk R) :
    ∃ I : EitherFilled x d n→Metric.ball a R × puncturedNativeDisk R, I (m q)=q ∧
      ContinuousAt I (m q) ∧ (∀ᶠ w in 𝓝 q,I (m w)=w) ∧
      ∀ᶠ y in 𝓝 (m q), m (I y)=y ∧ uniformizingMap G n C (origPunctPos (I y))=collarBase x d n G y := by
  let z : MatchedFull x d n G C := ⟨(m q,origPunctPos q),hm q⟩
  have hp : ¬eitherBranch x d n (m q) := by
    intro e; exact q.2.property.1 ((join_normproj (q.1.val,q.2.val)).symm.trans ((matchedBranch x d n G C z).mp e))
  obtain ⟨V,oV,hV,inj⟩ := collarBase_localInj x d G n hn (m q) hp
  obtain ⟨J,hJ,cJ,ps,un⟩ := actualSeam_selectedGerm x d n G C hn z hp
  change J (m q)=origPunctPos q at hJ
  letI : Nonempty (Metric.ball a R × puncturedNativeDisk R) := ⟨q⟩
  let P := (punctBoxPos_open a R).toOpenPartialHomeomorph (origPunctPos (a:=a) (R:=R))
  have qsrc : q∈P.source := by rw [show P.source=Set.univ from Topology.IsOpenEmbedding.toOpenPartialHomeomorph_source ..]; trivial
  have qt : J (m q)∈P.target := hJ ▸ P.map_source qsrc
  let I := P.symm ∘ J
  have eI : I (m q)=q := by change P.symm (J (m q))=_; rw [hJ]; exact P.left_inv qsrc
  have ci : ContinuousAt I (m q) := (P.symm.continuousOn.continuousAt (P.open_target.mem_nhds qt)).comp cJ
  refine ⟨I,eI,ci,?_,?_⟩
  · filter_upwards [(origPunctPos_continuous (a:=a) (R:=R)).continuousAt.tendsto.eventually un] with w hw
    change P.symm (J (m w))=w
    rw [hw (m w) (hm w).2]; apply P.left_inv
    rw [show P.source=Set.univ from Topology.IsOpenEmbedding.toOpenPartialHomeomorph_source ..]; trivial
  · have m0 : m (I (m q))∈V := by rw [eI]; exact hV
    filter_upwards [cJ.preimage_mem_nhds (P.open_target.mem_nhds qt),ps,oV.mem_nhds hV,
      (m.continuous.continuousAt.comp ci).preimage_mem_nhds (oV.mem_nhds m0)] with y hy py vy uy
    have e : origPunctPos (I y)=J y := P.right_inv hy
    have ephy := e ▸ py.2
    exact ⟨inj uy vy ((hm _).2.symm.trans ephy),ephy⟩
include hn in
theorem actualBothGerms (side : Bool) (a : axisPlane) (ha : a.val∈C.chart.source)
    (hp : C.chart a.val∈range (originalCollarAmbient x d G side)) :
    ∃ R : ℝ, 0<R ∧ ∃ m : C(Metric.ball a R × puncturedNativeDisk R,EitherFilled x d n),
      punctAxisPosting x d G C n m ∧
      (∀ q,match side,m q with | true,.inl _ => True | false,.inr _ => True | _,_ => False) ∧
      ∀ q,∃ I : EitherFilled x d n → Metric.ball a R × puncturedNativeDisk R,
        I (m q)=q ∧ ContinuousAt I (m q) ∧ (∀ᶠ w in 𝓝 q,I (m w)=w) ∧
        ∀ᶠ y in 𝓝 (m q),m (I y)=y ∧ uniformizingMap G n C (origPunctPos (I y))=collarBase x d n G y := by
  obtain ⟨R,hr,m,post,side',_⟩ := actualTwoSidePostedLeftInverse x d G C n hn side a ha hp
  exact ⟨R,hr,m,post,side',reciprocalGerm_at_posted x d G C n hn a R m post⟩
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01.actualBothGerms
