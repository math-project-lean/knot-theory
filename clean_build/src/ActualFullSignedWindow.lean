import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01Data

import ActualOutgoingOrdinaryWindow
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

include hn hS hPositive in
theorem outgoing763_full_signed_window (a : axisPlane) (ha : a.val∈(C).chart.source)
    (hp : (C).chart a.val∈range (originalCollarAmbient x d G true)) :
    ∃ r : ℝ,0<r ∧ ∃ U : Set (ActualOutgoingFilledSeam x d n),IsOpen U ∧
      ∃ E : punctBox (a:=a) (R:=r) ≃ₜ U,
      (∀ q,(E q).val.val.2∉range (capBranchInclusion x d n) ∧
        origPunctPos q∈OffAxisSource n C ∧
        originalCollarAmbient x d G true (E q).val.val.1 = uniformizingMap G n C (origPunctPos q)) ∧
      (∀ k q, (E ((origPositive n)^[k] q)).val.val.2 =
        (capFilledPositiveDeck x d n)^[k] (E q).val.val.2) ∧
      (∀ q w, capBranchedProjection x d n (E q).val.val.2 =
        capBranchedProjection x d n (E w).val.val.2 ↔
        ∃ j : Fin n,q=(origPositive n)^[j.val] w) ∧
      (∀ β : ℝ,
        let W := (fun q => (E q).val.val.2) '' {q | (E q).val.val.1.2.val < β}
        capBranchedProjection x d n ⁻¹' (capBranchedProjection x d n '' W)=W) := by
  obtain ⟨r,hr,U,hU,E,post,back,deck,inv⟩ := (GG01Data.ofActual x d n hn S hS hPositive).outgoing p a ha hp
  have iter (k : ℕ) (q : punctBox (a:=a) (R:=r)) :
      (E ((origPositive n)^[k] q)).val.val.2 =
      (capFilledPositiveDeck x d n)^[k] (E q).val.val.2 := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
      exact (deck _).trans (congrArg (capFilledPositiveDeck x d n) ih)
  refine ⟨r,hr,U,hU,E,post,iter,?_,?_⟩
  · intro q w
    rw [GG02.originalFullCapProjection_fiber_iff_orbit x d n hn]
    constructor
    · rintro ⟨j,hj⟩
      refine ⟨j,E.injective (Subtype.ext (outgoing758_capParameter_injective x d n ?_))⟩
      exact hj.trans (iter j.val w).symm
    · rintro ⟨j,rfl⟩
      exact ⟨j,iter j.val w⟩
  · intro β W
    apply Set.Subset.antisymm _ (Set.subset_preimage_image _ _)
    rintro z ⟨w,⟨q,hq,rfl⟩,hz⟩
    obtain ⟨j,hj⟩ := (GG02.originalFullCapProjection_fiber_iff_orbit x d n hn _ _).mp hz.symm
    refine ⟨(origPositive n)^[j.val] q,?_,(iter j.val q).trans hj.symm⟩
    have eq : (E ((origPositive n)^[j.val] q)).val.val.1=(E q).val.val.1 := by
      apply outgoing758_parameter_of_projection x d n
      rw [iter]
      exact GG02.originalFullCapProjection_iterate x d n _ j.val
    change (E ((origPositive n)^[j.val] q)).val.val.1.2.val < β
    rw [eq]
    exact hq
#print axioms outgoing763_full_signed_window
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01
