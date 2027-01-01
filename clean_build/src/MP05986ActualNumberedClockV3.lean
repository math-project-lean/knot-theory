import MP05984ReorientedAdjacentConsumer
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.MP05986
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open SourceCapClockwiseDeck SourceActualCapPositiveDeck SourceCapSourceNormalSign
open DG08
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
theorem previous_add_one (j : Fin n) (hj : 0<j.val) :
    let : NeZero n := ⟨hn.ne'⟩
    currentPreviousSheet n j + 1 = j := by
  let : NeZero n := ⟨hn.ne'⟩
  have hs : (currentPreviousSheet n j).val + 1 = j.val := by
    dsimp [currentPreviousSheet]; omega
  apply Fin.ext
  have h1 : (1 : Fin n).val = 1 := by
    change 1 % n = 1
    exact Nat.mod_eq_of_lt (by omega)
  rw [Fin.val_add,h1,hs,Nat.mod_eq_of_lt j.isLt]
theorem numbered_positive_previous (j : Fin n) (hj : 0<j.val) :
    currentRadialPositiveDeck x d n
      (currentNumberedRadialSheet x d n hn (currentPreviousSheet n j)) =
    currentNumberedRadialSheet x d n hn j := by
  rw [currentNumberedRadialSheet_positiveDeck x d n hn, previous_add_one n hn j hj]
theorem clockwise_positive_numbered (j : Fin n) (hj : 0<j.val)
    (hk : sourceNormalSign x d=1) :
    capClockwiseSlitIndex x d n (currentNumberedRadialSheet x d n hn j) =
      currentNumberedRadialSheet x d n hn (currentPreviousSheet n j) := by
  apply Subtype.ext
  change capClockwiseDeck x d n _ = _
  rw [capClockwiseDeck,ite_eq_left hk]
  apply (capPositiveDeck x d n).injective
  rw [(capPositiveDeck x d n).apply_symm_apply]
  exact (congrArg Subtype.val (numbered_positive_previous x d n hn j hj)).symm
theorem clockwise_negative_numbered (j : Fin n) (hj : 0<j.val)
    (hk : sourceNormalSign x d= -1) :
    capClockwiseSlitIndex x d n
      (currentNumberedRadialSheet x d n hn (currentPreviousSheet n j)) =
      currentNumberedRadialSheet x d n hn j := by
  have hk1 : sourceNormalSign x d ≠ 1 := by rw [hk]; norm_num
  apply Subtype.ext
  change capClockwiseDeck x d n _ = _
  rw [capClockwiseDeck,ite_eq_right hk1]
  exact congrArg Subtype.val (numbered_positive_previous x d n hn j hj)
#print axioms clockwise_positive_numbered
#print axioms clockwise_negative_numbered
end KnotHolonomy.ContractRevision20261117.SourceForward0306.MP05986
