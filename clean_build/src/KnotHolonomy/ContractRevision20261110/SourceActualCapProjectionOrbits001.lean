import KnotHolonomy.ContractRevision20261109.SourceCapFilledDeckPeriod

/-!
The literal filled-cap projection has exactly the orbits of its already
constructed positive deck away from the actual branch divisor.  The
integer is read from the existing ZMod coordinate of the SAME covering
fiber, not from a newly selected covering or normal root.

This is the missing actual fiber comparison used to descend the SAME
invariant metric.  It supplies no metric, operator, or index assumption.
-/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function

namespace KnotHolonomy.ContractRevision20261110.SourceActualCapProjectionOrbits001
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts SourceActualSeifertCap SourceActualCapCyclicCover
open SourceActualCapCyclicFibers SourceActualCapPositiveDeck SourceActualCapSlitDeck
open SourceCapBranchedCarrier SourceCapFullDiskTransition SourceCapFilledDeckSmooth SourceCapFilledDeckPeriod

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)

include hn in
theorem capCyclic_same_fiber_positive_orbit
    (a b : CapCyclicComplementCover x d n)
    (hab : capCyclicCoverProjection x d n a = capCyclicCoverProjection x d n b) :
    ∃ k : ℕ, k < n ∧ (capPositiveDeck x d n)^[k] a = b := by
  letI : NeZero n := ⟨hn.ne'⟩
  let y := capCyclicCoverProjection x d n a
  let a0 : capCyclicCoverProjection x d n ⁻¹' {y} := ⟨a,rfl⟩
  let b0 : capCyclicCoverProjection x d n ⁻¹' {y} := ⟨b,hab.symm⟩
  let r : ZMod n := capCyclicFiberCoordinate x d n y b0 -
    capCyclicFiberCoordinate x d n y a0
  refine ⟨r.val,ZMod.val_lt r,?_⟩
  have he : (capPositiveDeckFiber x d n y)^[r.val] a0 = b0 := by
    apply capCyclicFiberCoordinate_injective x d n y
    rw [capPositiveDeckFiber_iterate_coordinate,ZMod.natCast_zmod_val]
    dsimp only [r]
    abel
  have hv := congrArg Subtype.val he
  rw [capPositiveDeckFiber_iterate_val] at hv
  exact hv

include hn in
theorem capFilled_same_cover_fiber_positive_orbit
    (a b : CapCyclicComplementCover x d n)
    (hab : capBranchedProjection x d n (capCoverInclusion x d n a) =
      capBranchedProjection x d n (capCoverInclusion x d n b)) :
    ∃ k : ℕ, k < n ∧
      (capFilledPositiveDeck x d n)^[k] (capCoverInclusion x d n a) =
        capCoverInclusion x d n b := by
  have hp : capCyclicCoverProjection x d n a = capCyclicCoverProjection x d n b :=
    Subtype.ext hab
  obtain ⟨k,hk,he⟩ := capCyclic_same_fiber_positive_orbit x d n hn a b hp
  refine ⟨k,hk,?_⟩
  rw [capFilledPositiveDeck_iterate_cover,he]

theorem capFilledPositiveDeck_iterate_projection
    (z : CapFilledCarrier x d n) (k : ℕ) :
    capBranchedProjection x d n ((capFilledPositiveDeck x d n)^[k] z) =
      capBranchedProjection x d n z := by
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [Function.iterate_succ_apply',capFilledPositiveDeck_projection,ih]

include hn in
theorem capFilled_same_punctured_fiber_positive_orbit
    (a b : CapFilledCarrier x d n)
    (ha : a ∈ range (capCoverInclusion x d n))
    (hb : b ∈ range (capCoverInclusion x d n)) :
    capBranchedProjection x d n a = capBranchedProjection x d n b ↔
      ∃ k : ℕ, k < n ∧ (capFilledPositiveDeck x d n)^[k] a = b := by
  obtain ⟨a0,rfl⟩ := ha
  obtain ⟨b0,rfl⟩ := hb
  constructor
  · exact capFilled_same_cover_fiber_positive_orbit x d n hn a0 b0
  · rintro ⟨k,_hk,he⟩
    exact (capFilledPositiveDeck_iterate_projection x d n (capCoverInclusion x d n a0) k).symm.trans
      (congrArg (capBranchedProjection x d n) he)

#print axioms capCyclic_same_fiber_positive_orbit
#print axioms capFilled_same_cover_fiber_positive_orbit
#print axioms capFilled_same_punctured_fiber_positive_orbit
end KnotHolonomy.ContractRevision20261110.SourceActualCapProjectionOrbits001
