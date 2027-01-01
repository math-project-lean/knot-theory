import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01CapFaceTopology
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01OutgoingFilledNative
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01SignedIncomingHomeomorphism
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01SignedOutgoingHomeomorphism
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Function
open scoped Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306
open Geometry Geometry.GG01
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SingularAnalysis NormalCone
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier SourceUnknotNormalCoordinates
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment SourceActualTwoCapGluing001 SourceActualIncomingAttachment001
open GG25Canonical GP01 GG13

open GG17 GG13CoverNative SourceCapBranchedTopology SourceNativeDiskPositiveLift
open SourceNativeNormalRadial SourceActualCapNativeCoverTransition
open SourceNativeDiskWinding SourceNativeDiskRadial SourceNativeProductAngleCover
open SourceActualSeifertCap SourceActualCapCyclicCover SourceActualCapPositiveDeck
open SourceActualCapNormalCharts SourceActualCapLocalNativeTube SourceActualCapContractibleCharts
open ASDNormalConventions
universe u
structure GG01Data (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
    (S : ASDSetup.Raw.{u} d.disk n x.omega) : Prop where
  full_domain (p : Completion.Surface d.disk) (q : EitherFilled x d n) :
    collarBase x d n S.completion q ∈ (S.atlas.charts p).chart.chart.target ↔
      ∃ z : MatchedFull x d n S.completion (S.atlas.charts p).chart,z.val.1=q
  overlap (p : Completion.Surface d.disk) (z : MatchedFull x d n S.completion (S.atlas.charts p).chart) :
    (actualTwoCapOverlap x d S.completion (actualTwoCapPoint x d (eitherParameter x d n z.val.1))).val =
      uniformizingMap S.completion n (S.atlas.charts p).chart z.val.2
  branch (p : Completion.Surface d.disk) (z : MatchedFull x d n S.completion (S.atlas.charts p).chart) :
    eitherBranch x d n z.val.1 ↔ normalProjection z.val.2=0
  outgoing_full_face (p : Completion.Surface d.disk) (a : axisPlane) (ha : a.val∈(S.atlas.charts p).chart.chart.source)
      (hp : (S.atlas.charts p).chart.chart a.val∈range (originalCollarAmbient x d S.completion true)) :
    ∃ R : ℝ,0<R ∧ ∃ c : CapSurface x,∃ k : C(axisBox a R,UnitS3 × capAttachmentTimeOpen x d),
    ∃ A : C(axisBox a R,ActualCapNativeFace x d n c),∀ q,
      ∃ m : MatchedFull x d n S.completion (S.atlas.charts p).chart,
      ∃ z : ActualOutgoingFilledSeam x d n,m.val=(Sum.inl z,originalBoxPos q) ∧
      z.val=(k (boxPower n q),(A q).val.1) ∧
      capLocalNativeTube x d c (capFullLocalProductCover x d n c (A q).val.2)=capOrdinaryBall x d (k (boxPower n q)) ∧
      ((A q).val.1∉range (capBranchInclusion x d n) ↔ q.2.val≠0)
  incoming (p : Completion.Surface d.disk) (a : axisPlane) (ha : a.val∈(((S.atlas.charts p).chart)).chart.source)
    (hp : (((S.atlas.charts p).chart)).chart a.val∈range (originalCollarAmbient x d S.completion false)) :
    ∃ r : ℝ,0<r ∧ ∃ U : Set (IncomingNativeFilledSeam x d n),IsOpen U ∧
      ∃ E : punctBox (a:=a) (R:=r) ≃ₜ U,
      (∀ q,(E q).val.val.2≠0 ∧ origPunctPos q∈OffAxisSource n ((S.atlas.charts p).chart) ∧
        originalCollarAmbient x d S.completion false (E q).val.val.1=uniformizingMap S.completion n ((S.atlas.charts p).chart) (origPunctPos q)) ∧
      (∀ y : U, uniformizingMap S.completion n ((S.atlas.charts p).chart) (origPunctPos (E.symm y))=originalCollarAmbient x d S.completion false y.val.val.1) ∧
      (∀ q,(E (origPositive n q)).val.val.1=(E q).val.val.1 ∧
        (E (origPositive n q)).val.val.2=nativeNormalRotation (SourceFiniteFourier.deckRoot n) (E q).val.val.2) ∧
      ∀ y : U,∃ y' : U,y'.val.val.1=y.val.val.1 ∧
        y'.val.val.2=nativeNormalRotation (SourceFiniteFourier.deckRoot n) y.val.val.2 ∧ E.symm y'=origPositive n (E.symm y)
  outgoing (p : Completion.Surface d.disk) (a : axisPlane) (ha : a.val∈(((S.atlas.charts p).chart)).chart.source)
    (hp : (((S.atlas.charts p).chart)).chart a.val∈range (originalCollarAmbient x d S.completion true)) :
    ∃ r : ℝ,0<r ∧ ∃ U : Set (ActualOutgoingFilledSeam x d n),IsOpen U ∧
      ∃ E : punctBox (a:=a) (R:=r) ≃ₜ U,
      (∀ q,(E q).val.val.2∉range (capBranchInclusion x d n) ∧
        origPunctPos q∈OffAxisSource n ((S.atlas.charts p).chart) ∧
        originalCollarAmbient x d S.completion true (E q).val.val.1=uniformizingMap S.completion n ((S.atlas.charts p).chart) (origPunctPos q)) ∧
      (∀ y : U,uniformizingMap S.completion n ((S.atlas.charts p).chart) (origPunctPos (E.symm y))=originalCollarAmbient x d S.completion true y.val.val.1) ∧
      (∀ q,(E (origPositive n q)).val.val.2=actualFullCapPositiveDeckHomeomorph x d n hn (E q).val.val.2) ∧
      ∀ y : U, ∃ y' : U, y'.val.val.2=actualFullCapPositiveDeckHomeomorph x d n hn y.val.val.2 ∧
        E.symm y'=origPositive n (E.symm y)

namespace GG01Data
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions) (hPositive : PositiveNormalConvention S)
include hS hPositive in
theorem ofActual : GG01Data x d n hn S where
  full_domain p := originalFullSeam_domain x d n S p hn
  overlap p := matchedOverlap x d n S.completion (S.atlas.charts p).chart
  branch p := matchedBranch x d n S.completion (S.atlas.charts p).chart
  outgoing_full_face p a ha hp := by
    let C₀ := (S.atlas.charts p).chart
    obtain ⟨R,hr,c,k,L,H⟩ := actualOutgoingFilledNative x d S.completion C₀ n hn a ha hp
    let A : C(axisBox a R,ActualCapNativeFace x d n c) := ⟨fun q=>actualCapNativeFaceHomeomorph x d n c (L q),(actualCapNativeFaceHomeomorph x d n c).continuous.comp L.continuous⟩
    refine ⟨R,hr,c,k,A,?_⟩
    intro q
    let z : ActualOutgoingFilledSeam x d n := ⟨(k (boxPower n q),(A q).val.1),congrArg Subtype.val (H q).2.2.1⟩
    let m : MatchedFull x d n S.completion C₀ := ⟨(Sum.inl z,originalBoxPos q),(H q).1,(H q).2.1.symm⟩
    refine ⟨m,z,rfl,rfl,(actualCapNativeFace_projection x d n c (A q)).symm.trans (H q).2.2.1,?_⟩
    exact (actualCapNativeFace_punctured_iff x d n c (A q)).trans (not_congr (H q).2.2.2)
  incoming p := actualSignedIncomingHomeomorphism x d n hn S hS hPositive p
  outgoing p := actualSignedOutgoingHomeomorphism x d n hn S hS hPositive p
end GG01Data
end KnotHolonomy.ContractRevision20261117.SourceForward0306
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.GG01Data.ofActual
