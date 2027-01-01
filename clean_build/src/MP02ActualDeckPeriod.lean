import MP02PhysicalFourierNaturality
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
open Set Function CategoryTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.MP02.PhysicalPeriod
open KnotHolonomy.FullContracts20261013.FloerObjects KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts SourceActualSeifertCap SourceActualCapNormalCharts
open SourceActualCapCyclicCover SourceActualCapCyclicFibers SourceActualCapPositiveDeck
open SourceSubgroupFiberCoordinates SourceSubgroupDeck SourceActualCapPositiveMeridian SourceActualCapMeridianClock
open SourceCapBranchedCarrier SourceCapFullDiskTransition
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
def capCyclicFiberCoordinate (y : SourceCapComplement x d)
    (e : capCyclicCoverProjection x d n ⁻¹' {y}) : ZMod n :=
  Multiplicative.toAdd ((capCyclicFiberEquiv x d n y).symm e)

def capPositiveDeckFiber (y : SourceCapComplement x d)
    (e : capCyclicCoverProjection x d n ⁻¹' {y}) :
    capCyclicCoverProjection x d n ⁻¹' {y} :=
  ⟨capPositiveDeck x d n e.val,(capPositiveDeck_projection x d n e.val).trans e.property⟩

theorem capPositiveDeckFiber_coordinate (y : SourceCapComplement x d)
    (e : capCyclicCoverProjection x d n ⁻¹' {y}) :
    capCyclicFiberCoordinate x d n y (capPositiveDeckFiber x d n y e)=
      capCyclicFiberCoordinate x d n y e+1 := by
  have h := subgroupProjectionFiberEquiv_action (capMeridianBasepoint x d)
    (capModuloCharacter x d n) (capUniversalPoint x d y) (capModuloCharacter_surjective x d n)
    (capPositiveMeridianClass x d)⁻¹ e
  rw [map_inv,inv_inv,capModuloCharacter_positive] at h
  exact congrArg Multiplicative.toAdd h

theorem capCyclicFiberCoordinate_injective (y : SourceCapComplement x d) :
    Injective (capCyclicFiberCoordinate x d n y) := by
  intro a b h
  apply (capCyclicFiberEquiv x d n y).symm.injective
  exact h

theorem capPositiveDeckFiber_iterate_coordinate (y : SourceCapComplement x d)
    (e : capCyclicCoverProjection x d n ⁻¹' {y}) (m : ℕ) :
    capCyclicFiberCoordinate x d n y ((capPositiveDeckFiber x d n y)^[m] e)=
      capCyclicFiberCoordinate x d n y e+(m : ZMod n) := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [Function.iterate_succ_apply',capPositiveDeckFiber_coordinate,ih]
      simp only [Nat.cast_add,Nat.cast_one,add_assoc]

theorem capPositiveDeckFiber_iterate_period (y : SourceCapComplement x d)
    (e : capCyclicCoverProjection x d n ⁻¹' {y}) :
    (capPositiveDeckFiber x d n y)^[n] e=e := by
  apply capCyclicFiberCoordinate_injective x d n y
  rw [capPositiveDeckFiber_iterate_coordinate]
  simp

theorem capPositiveDeckFiber_iterate_val (y : SourceCapComplement x d)
    (e : capCyclicCoverProjection x d n ⁻¹' {y}) (m : ℕ) :
    ((capPositiveDeckFiber x d n y)^[m] e).val=(capPositiveDeck x d n)^[m] e.val := by
  induction m with
  | zero => rfl
  | succ m ih =>
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
      change capPositiveDeck x d n (((capPositiveDeckFiber x d n y)^[m] e).val)=_
      rw [ih]

theorem capPositiveDeck_iterate_period (e : CapCyclicComplementCover x d n) :
    (capPositiveDeck x d n)^[n] e=e := by
  let a : capCyclicCoverProjection x d n ⁻¹' {capCyclicCoverProjection x d n e} := ⟨e,rfl⟩
  have h := congrArg Subtype.val (capPositiveDeckFiber_iterate_period x d n _ a)
  rw [capPositiveDeckFiber_iterate_val] at h
  exact h

theorem capFilledPositiveDeck_iterate_cover (e : CapCyclicComplementCover x d n) (m : ℕ) :
    (capFilledPositiveDeck x d n)^[m] (capCoverInclusion x d n e)=
      capCoverInclusion x d n ((capPositiveDeck x d n)^[m] e) := by
  induction m with
  | zero => rfl
  | succ m ih =>
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih]
      rfl

theorem capFilledPositiveDeck_iterate_axis (p : CapSurface x) (m : ℕ) :
    (capFilledPositiveDeck x d n)^[m] (capBranchInclusion x d n p)=capBranchInclusion x d n p := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply',ih,capFilledPositiveDeck_axis]

theorem capFilledPositiveDeck_iterate_period (z : CapFilledCarrier x d n) :
    (capFilledPositiveDeck x d n)^[n] z=z := by
  cases z with
  | inl e =>
      change (capFilledPositiveDeck x d n)^[n] (capCoverInclusion x d n e)=_
      rw [capFilledPositiveDeck_iterate_cover,capPositiveDeck_iterate_period]
      rfl
  | inr p => exact capFilledPositiveDeck_iterate_axis x d n p n


#print axioms capFilledPositiveDeck_iterate_period
end KnotHolonomy.ContractRevision20261117.SourceForward0306.MP02.PhysicalPeriod
