import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01SignedOutgoingHomeomorphism
import GG02OriginalFullProjectionFibers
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
open GG17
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
set_option allowUnsafeReducibility true in
attribute [local reducible] ActualOutgoingFilledSeam punctBox axisPlane
set_option warn.classDefReducibility false in
attribute [local instance] incomingNativeSeamTopology

open SourceCapFullDiskTransition

theorem outgoing758_capParameter_injective :
    Injective (fun z : ActualOutgoingFilledSeam x d n => z.val.2) := by
  intro z w h
  apply Subtype.ext
  apply Prod.ext _ h
  apply (capAttachmentCapPoint_isOpenEmbedding x d).injective
  apply Subtype.ext
  exact z.property.symm.trans ((congrArg (fun c => (capBranchedProjection x d n c).val) h).trans w.property)

theorem outgoing758_parameter_of_projection
    (z w : ActualOutgoingFilledSeam x d n)
    (h : capBranchedProjection x d n z.val.2=capBranchedProjection x d n w.val.2) :
    z.val.1=w.val.1 := by
  apply (capAttachmentCapPoint_isOpenEmbedding x d).injective
  apply Subtype.ext
  exact z.property.symm.trans ((congrArg Subtype.val h).trans w.property)

include hn hS hPositive in
theorem outgoing758_actual_signed_finite_fibres (a : axisPlane) (ha : a.val∈(C).chart.source)
    (hp : (C).chart a.val∈range (originalCollarAmbient x d G true)) :
    ∃ r : ℝ,0<r ∧ ∃ U : Set (ActualOutgoingFilledSeam x d n),IsOpen U ∧
      ∃ E : punctBox (a:=a) (R:=r) ≃ₜ U,
      (∀ q, originalCollarAmbient x d G true (E q).val.val.1 = uniformizingMap G n C (origPunctPos q)) ∧
      (∀ k q, (E ((origPositive n)^[k] q)).val.val.2 =
        (capFilledPositiveDeck x d n)^[k] (E q).val.val.2) ∧
      (∀ q w, capBranchedProjection x d n (E q).val.val.2 =
        capBranchedProjection x d n (E w).val.val.2 ↔
        ∃ j : Fin n,q=(origPositive n)^[j.val] w) ∧
      (∀ z : ActualOutgoingFilledSeam x d n, (∃ w : U,
        capBranchedProjection x d n z.val.2=capBranchedProjection x d n w.val.val.2) → z∈U) := by
  obtain ⟨r,hr,U,hU,E,post,back,deck,inv⟩ := actualSignedOutgoingHomeomorphism x d n hn S hS hPositive p a ha hp
  have iter (k : ℕ) (q : punctBox (a:=a) (R:=r)) :
      (E ((origPositive n)^[k] q)).val.val.2 =
      (capFilledPositiveDeck x d n)^[k] (E q).val.val.2 := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
      exact (deck _).trans (congrArg (capFilledPositiveDeck x d n) ih)
  refine ⟨r,hr,U,hU,E,(fun q => (post q).2.2),iter,?_,?_⟩
  · intro q w
    rw [GG02.originalFullCapProjection_fiber_iff_orbit x d n hn]
    constructor
    · rintro ⟨j,hj⟩
      refine ⟨j,E.injective (Subtype.ext (outgoing758_capParameter_injective x d n ?_))⟩
      exact hj.trans (iter j.val w).symm
    · rintro ⟨j,rfl⟩
      exact ⟨j,iter j.val w⟩
  · rintro z ⟨w,hw⟩
    obtain ⟨j,hj⟩ := (GG02.originalFullCapProjection_fiber_iff_orbit x d n hn _ _).mp hw
    have hz : z=(E ((origPositive n)^[j.val] (E.symm w))).val := by
      apply outgoing758_capParameter_injective x d n
      change z.val.2=(E ((origPositive n)^[j.val] (E.symm w))).val.val.2
      rw [iter,E.apply_symm_apply]
      exact hj
    rw [hz]
    exact (E _).property
#print axioms outgoing758_capParameter_injective
#print axioms outgoing758_parameter_of_projection
#print axioms outgoing758_actual_signed_finite_fibres
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01
