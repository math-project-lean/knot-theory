import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01Data

import Native767FiniteRoots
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
attribute [local reducible] IncomingNativeFilledSeam punctBox axisPlane
set_option warn.classDefReducibility false in
attribute [local instance] incomingNativeSeamTopology

open SourceCapFullDiskTransition SourceActualCapNativeCoverTransition


include hn hS hPositive in
theorem incoming767_actual_signed_finite_fibres (a : axisPlane) (ha : a.val∈(C).chart.source)
    (hp : (C).chart a.val∈range (originalCollarAmbient x d G false)) :
    ∃ r : ℝ,0<r ∧ ∃ U : Set (IncomingNativeFilledSeam x d n),IsOpen U ∧
      ∃ E : punctBox (a:=a) (R:=r) ≃ₜ U,
      (∀ q,(E q).val.val.2≠0 ∧ origPunctPos q∈OffAxisSource n C ∧
        originalCollarAmbient x d G false (E q).val.val.1=uniformizingMap G n C (origPunctPos q)) ∧
      (∀ k q,(E ((origPositive n)^[k] q)).val.val.1=(E q).val.val.1 ∧
        (E ((origPositive n)^[k] q)).val.val.2=
          (nativeNormalRotation (SourceFiniteFourier.deckRoot n))^[k] (E q).val.val.2) ∧
      (∀ q w,(E q).val.val.1=(E w).val.val.1 ↔ ∃ j : Fin n,q=(origPositive n)^[j.val] w) ∧
      ∀ z : IncomingNativeFilledSeam x d n,(∃ w : U,z.val.1=w.val.val.1) → z∈U := by
  obtain ⟨r,hr,U,hU,E,H,back,deck,inv⟩ := (GG01Data.ofActual x d n hn S hS hPositive).incoming p a ha hp
  have iter (k : ℕ) (q : punctBox (a:=a) (R:=r)) :
      (E ((origPositive n)^[k] q)).val.val.1=(E q).val.val.1 ∧
      (E ((origPositive n)^[k] q)).val.val.2=
        (nativeNormalRotation (SourceFiniteFourier.deckRoot n))^[k] (E q).val.val.2 := by
    induction k with
    | zero => exact ⟨rfl,rfl⟩
    | succ k ih =>
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
      exact ⟨(deck _).1.trans ih.1,(deck _).2.trans (congrArg _ ih.2)⟩
  have fibre (z w : IncomingNativeFilledSeam x d n) (hw : w.val.2≠0) (eq : z.val.1=w.val.1) :
      ∃ j : Fin n,z.val.2=(nativeNormalRotation (SourceFiniteFourier.deckRoot n))^[j.val] w.val.2 := by
    apply native767_finite_root_orbit n hn _ _ hw
    rw [z.property,w.property,eq]
  refine ⟨r,hr,U,hU,E,H,iter,?_,?_⟩
  · intro q w
    constructor
    · intro eq
      obtain ⟨j,hj⟩ := fibre (E q).val (E w).val (H w).1 eq
      refine ⟨j,E.injective (Subtype.ext (Subtype.ext (Prod.ext ?_ ?_)))⟩
      · exact eq.trans (iter j.val w).1.symm
      · exact hj.trans (iter j.val w).2.symm
    · rintro ⟨j,rfl⟩
      exact (iter j.val w).1
  · rintro z ⟨w,hw⟩
    have nz : w.val.val.2≠0 := by simpa only [E.apply_symm_apply] using (H (E.symm w)).1
    obtain ⟨j,hj⟩ := fibre z w.val nz hw
    have eq : z=(E ((origPositive n)^[j.val] (E.symm w))).val := by
      apply Subtype.ext
      apply Prod.ext
      · rw [(iter j.val _).1,E.apply_symm_apply]
        exact hw
      · rw [(iter j.val _).2,E.apply_symm_apply]
        exact hj
    rw [eq]
    exact (E _).property
#print axioms incoming767_actual_signed_finite_fibres
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01
