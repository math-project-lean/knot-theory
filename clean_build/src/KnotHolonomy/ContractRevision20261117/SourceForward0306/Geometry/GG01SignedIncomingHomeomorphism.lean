import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01ActualIncomingPositiveTraceClass
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01IncomingPhaseMonodromy
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01IncomingCommonCapWindow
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

open SourceNativeNormalRadial SourceActualCapNativeCoverTransition
include hn hS hPositive in
theorem actualSignedIncomingHomeomorphism (a : axisPlane) (ha : a.val∈(C).chart.source)
    (hp : (C).chart a.val∈range (originalCollarAmbient x d G false)) :
    ∃ r : ℝ,0<r ∧ ∃ U : Set (IncomingNativeFilledSeam x d n),IsOpen U ∧
      ∃ E : punctBox (a:=a) (R:=r) ≃ₜ U,
      (∀ q,(E q).val.val.2≠0 ∧ origPunctPos q∈OffAxisSource n C ∧
        originalCollarAmbient x d G false (E q).val.val.1=uniformizingMap G n C (origPunctPos q)) ∧
      (∀ y : U, uniformizingMap G n C (origPunctPos (E.symm y))=originalCollarAmbient x d G false y.val.val.1) ∧
      (∀ q,(E (origPositive n q)).val.val.1=(E q).val.val.1 ∧
        (E (origPositive n q)).val.val.2=nativeNormalRotation (SourceFiniteFourier.deckRoot n) (E q).val.val.2) ∧
      ∀ y : U,∃ y' : U,y'.val.val.1=y.val.val.1 ∧
        y'.val.val.2=nativeNormalRotation (SourceFiniteFourier.deckRoot n) y.val.val.2 ∧ E.symm y'=origPositive n (E.symm y) := by
  obtain ⟨r,hr,k,f,hk,hf,emb⟩ := incomingJointWindow x d G C n hn a ha hp
  obtain ⟨h,hh,v,pos⟩ := actualIncomingPhaseClass x d n S hS hPositive p hn a ha hp hr k
    (fun q=>(hk (incDiskBox q)).1) (fun q=>(hk q).2)
  let K (q : punctBox (a:=a) (R:=r)) := k (boxPower n (incDiskBox q))
  have ek (q) : (f q).val.1=K q := by
    apply (originalCollar_embedding x d G false).injective
    rw [(hf q).2.2]
    change (C).chart (normalUniformizingCoordinates n (axisBoxJoin (q.1.val,q.2.val)))=originalCollarAmbient x d G false (K q)
    rw [join_cov]; exact (hk (boxPower n (incDiskBox q))).1.symm
  have eh (q) : coverMap n (f q).val.2=(h (q.1,nativeDiskCover n r q.2)).val := by
    rw [(f q).property,hh]; exact congrArg (fun s=>unknotNormalReadout (incomingCapAmbient x d s)) (ek q)
  let F : C(punctBox (a:=a) (R:=r),puncturedNativeDisk incomingNormalBound) :=
    ⟨fun q=>⟨(f q).val.2,(hf q).1,by rw [←coverMap_norm n (f q).val.2,eh]; exact (h _).property.2⟩,
      ((continuous_snd.comp continuous_subtype_val).comp f.continuous).subtype_mk _⟩
  have deck := incomingAll_of_phase n hn F h (fun q=>Subtype.ext (eh q)) v pos
  let U := range f
  let E := emb.isEmbedding.toHomeomorph
  have ep (q : punctBox (a:=a) (R:=r)) : (E (origPositive n q)).val.val.1=(E q).val.val.1 := by
    change (f (origPositive n q)).val.1=(f q).val.1
    rw [ek,ek]; exact congrArg (fun z : puncturedNativeDisk r=>k (incDiskBox (q.1,z))) (nativeDiskPositiveDeck_cover n hn r q.2)
  have en (q : punctBox (a:=a) (R:=r)) : (E (origPositive n q)).val.val.2=nativeNormalRotation (SourceFiniteFourier.deckRoot n) (E q).val.val.2 :=
    congrArg Subtype.val (deck q)
  refine ⟨r,hr,U,emb.isOpen_range,E,hf,?_,fun q=>⟨ep q,en q⟩,?_⟩
  · intro y; have h0 := (hf (E.symm y)).2.2.symm
    exact h0.trans (congrArg (fun s : IncomingNativeFilledSeam x d n=>originalCollarAmbient x d G false s.val.1) (congrArg Subtype.val (E.apply_symm_apply y)))
  · intro y; refine ⟨E (origPositive n (E.symm y)),?_,?_,E.symm_apply_apply _⟩
    · simpa only [E.apply_symm_apply] using ep (E.symm y)
    · simpa only [E.apply_symm_apply] using en (E.symm y)
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01.actualSignedIncomingHomeomorphism
