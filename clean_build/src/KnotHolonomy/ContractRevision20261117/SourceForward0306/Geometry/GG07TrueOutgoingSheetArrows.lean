import KnotHolonomy.ContractRevision20261114.ActualCapFilledPositiveDeckPeriod074
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG06OriginalFilledProjection
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology
open scoped Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG07
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts SourceActualSeifertCap SourceCapBranchedCarrier SourceCapBranchedTopology
open SourceActualCapCyclicCover SourceActualCapPositiveDeck SourceActualCapCyclicFibers
open KnotHolonomy.ContractRevision20261114 SourceCapInteriorPositiveDeckHomeomorphism074
open SourceCapFullDiskTransition SourceCapPositiveDeckMonodromy SourceCapFilledPositiveDeckHomeomorphism074 ActualCapFilledPositiveDeckPeriod074
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
local notation "F" => capFilledPositiveDeck x d n
local notation "Y" => CapFilledCarrier x d n
theorem samePiece_comp (i j : ℕ) (r : Y) : F^[i] (F^[j] r) = F^[i+j] r :=
  (Function.iterate_add_apply ..).symm
theorem samePiece_inverse (k : ℕ) (le : k ≤ n) (r : Y) :
    F^[n-k] (F^[k] r) = r ∧ F^[k] (F^[n-k] r) = r := by
  constructor
  · rw [samePiece_comp,Nat.sub_add_cancel le,capFilledPositiveDeck_iterate_period]; rfl
  · rw [samePiece_comp,show k+(n-k)=n by omega,capFilledPositiveDeck_iterate_period]; rfl
theorem samePiece_axis (k : ℕ) (p : _) : F^[k] (Sum.inr p : Y) = .inr p := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply',ih]; rfl
open GG01
theorem regularClock_iterate (b : SourceCapComplement x d)
    (e : capCyclicCoverProjection x d n ⁻¹' {b}) (k : ℕ) :
    capCyclicFiberCoordinate x d n b ((capPositiveDeckFiber x d n b)^[k] e) =
      capCyclicFiberCoordinate x d n b e + (k : ZMod n) := by
  induction k with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply',capPositiveDeckFiber_coordinate,ih,Nat.cast_succ,add_assoc]
theorem regularSheet_free (hn : 0 < n) (r : CapCyclicComplementCover x d n) (i j : Fin n)
    (h : F^[i.val] (.inl r : Y) = F^[j.val] (.inl r : Y)) : i = j := by
  letI : NeZero n := ⟨hn.ne'⟩
  let b := capCyclicCoverProjection x d n r
  let e : capCyclicCoverProjection x d n ⁻¹' {b} := ⟨r,rfl⟩
  let inc (q : capCyclicCoverProjection x d n ⁻¹' {b}) : Y := .inl q.val
  have lift : Semiconj inc (capPositiveDeckFiber x d n b) F := fun _ => rfl
  have hi : Function.Injective inc := fun _ _ eq => Subtype.ext (Sum.inl.inj eq)
  have clock := congrArg (capCyclicFiberCoordinate x d n b)
    (hi (((lift.iterate_right i.val) e).trans (h.trans ((lift.iterate_right j.val) e).symm)))
  rw [regularClock_iterate,regularClock_iterate] at clock
  have v := congrArg ZMod.val (add_left_cancel clock)
  exact Fin.ext (by simpa only [ZMod.val_natCast_of_lt i.isLt,ZMod.val_natCast_of_lt j.isLt] using v)
#print axioms samePiece_comp
#print axioms samePiece_inverse
#print axioms samePiece_axis
#print axioms regularSheet_free
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG07
