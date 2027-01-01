import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01SignedOutgoingInverse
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
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) 
open GG17 GG13CoverNative
open SourceNativeDiskWinding SourceNativeDiskRadial SourceNativeProductAngleCover SourceCapLocalNativeLift
variable (n : ℕ) (hn : 0<n)
open SourceActualSeifertCap SourceActualCapCyclicCover
open KnotHolonomy.Geometry.SeifertRadialPushIn (ClosedBall4)
open SourceNativeDiskPositiveLift SourceActualCapPositiveDeck SourceActualCapCyclicFibers
open SourceCapPointMeridianCharacter SourceCapBranchedTopology
universe u
open ASDNormalConventions
variable (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hPositive : PositiveNormalConvention S) (p : Completion.Surface d.disk)
set_option quotPrecheck false
local notation "C" => (S.atlas.charts p).chart
local notation "G" => S.completion
include hn hS hPositive in
theorem actualSignedOutgoingHomeomorphism (a : axisPlane) (ha : a.val∈(C).chart.source)
    (hp : (C).chart a.val∈range (originalCollarAmbient x d G true)) :
    ∃ r : ℝ,0<r ∧ ∃ U : Set (ActualOutgoingFilledSeam x d n),IsOpen U ∧
      ∃ E : punctBox (a:=a) (R:=r) ≃ₜ U,
      (∀ q,(E q).val.val.2∉range (capBranchInclusion x d n) ∧
        origPunctPos q∈OffAxisSource n C ∧
        originalCollarAmbient x d G true (E q).val.val.1=uniformizingMap G n C (origPunctPos q)) ∧
      (∀ y : U,uniformizingMap G n C (origPunctPos (E.symm y))=originalCollarAmbient x d G true y.val.val.1) ∧
      (∀ q,(E (origPositive n q)).val.val.2=actualFullCapPositiveDeckHomeomorph x d n hn (E q).val.val.2) ∧
      ∀ y : U, ∃ y' : U, y'.val.val.2=actualFullCapPositiveDeckHomeomorph x d n hn y.val.val.2 ∧
        E.symm y'=origPositive n (E.symm y) := by
  obtain ⟨r,hr,H,k,L,m,_,_,side,post,_,plus,emb⟩ := actualOutgoingSignedInverse x d n hn S hS hPositive p a ha hp
  choose f eq cap using side
  have ce : ((Sum.inl : ActualOutgoingFilledSeam x d n → EitherFilled x d n) ∘ f)=m := funext (fun q=>(eq q).symm)
  have fe : Topology.IsOpenEmbedding f := Topology.IsOpenEmbedding.of_comp f Topology.IsOpenEmbedding.inl (ce ▸ emb)
  let U := range f
  let A := fe.isEmbedding.toHomeomorph
  have eplus (q) : (A (origPositive n q)).val.val.2=actualFullCapPositiveDeckHomeomorph x d n hn (A q).val.val.2 := by
    change (f (origPositive n q)).val.2=actualFullCapPositiveDeckHomeomorph x d n hn (f q).val.2
    rw [cap,cap,plus]; rfl
  refine ⟨r,hr,U,fe.isOpen_range,A,?_,?_,eplus,?_⟩
  · intro q
    have h := post q
    have n0 := join_normproj (q.1.val,q.2.val)
    have hp : normalProjection (origPunctPos q)≠0 := fun e=>q.2.property.1 (n0.symm.trans e)
    have hd : origPunctPos q∈OffAxisSource n C := by rw [GG13.actualOffAxisSource_eq]; exact ⟨h.1,hp⟩
    let m' : MatchedFull x d n G C := ⟨(m q,origPunctPos q),h⟩
    have off : ¬eitherBranch x d n (m q) := fun w=>hp ((matchedBranch x d n G C m').mp w)
    rw [eq q] at off
    have ee := h.2; rw [eq q] at ee
    exact ⟨off,hd,ee.symm⟩
  · intro y
    have e := (post (A.symm y)).2
    rw [eq _] at e
    change uniformizingMap G n C (origPunctPos (A.symm y))=originalCollarAmbient x d G true (f (A.symm y)).val.1 at e
    exact e.trans (congrArg (fun s : ActualOutgoingFilledSeam x d n=>originalCollarAmbient x d G true s.val.1) (congrArg Subtype.val (A.apply_symm_apply y)))
  · intro y
    refine ⟨A (origPositive n (A.symm y)),?_,A.symm_apply_apply _⟩
    rw [eplus,A.apply_symm_apply]
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01.actualSignedOutgoingHomeomorphism
