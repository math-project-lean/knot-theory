import KnotHolonomy.Family.DoubleTwistCrossingSigns
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Data.Fintype.Card

/-!
# Actual oriented source order and Seifert reconnect permutation

Every dart is an actual indexed Circle crossing preimage. The rank is proved
to order the literal source clocks, and the successor has no actual crossing
preimage between consecutive clocks. Reconnect exchanges the two actual
branches after advancing the source. This module concerns diagram smoothing
combinatorics; it does not construct a surface or assert a genus.
-/

noncomputable section
open Set Function
open scoped Manifold ContDiff
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

namespace KnotHolonomy.Family.DoubleTwistSeifertPermutation
open SmoothTwistBox DoubleTwistLayout DoubleTwistCurve DoubleTwistEmbedding
open DoubleTwistCrossingIndex DoubleTwistProjectionRegular DoubleTwistDiagram
open KnotHolonomy.Unknotting.DiagramEquivalence

abbrev CrossingDart (m : ℕ) : Type := CrossingIndex m × Fin 2

/-- Actual source point of the indexed branch. -/
def dartPoint (m : ℕ) (d : CrossingDart m) : Circle := sourcePoint m d.1 d.2

def dartClock (m : ℕ) (d : CrossingDart m) : ℝ := sourceClock m d.1 d.2

/-- Four actual traversal blocks, with the two reversed phase indices reversed. -/
def sourceRankVal (m : ℕ) (d : CrossingDart m) : ℕ :=
  (![d.1.2.val, 2 * m + (2 * m - 1 - d.1.2.val),
    4 * m + (2 * m - 1 - d.1.2.val), 6 * m + d.1.2.val] : Fin 4 → ℕ)
      (physicalBoxTraversal d.1.1 d.2)

def sourceRank (m : ℕ) (d : CrossingDart m) : Fin (8 * m) :=
  ⟨sourceRankVal m d, by
    rcases d with ⟨⟨p, k⟩, i⟩
    have hk := k.isLt
    fin_cases p <;> fin_cases i <;>
      norm_num [sourceRankVal, physicalBoxTraversal] <;> omega⟩

theorem sourceRank_injective (m : ℕ) : Function.Injective (sourceRank m) := by
  rintro ⟨⟨p, k⟩, i⟩ ⟨⟨r, l⟩, j⟩ h
  have hk := k.isLt
  have hl := l.isLt
  have hv := congrArg Fin.val h
  fin_cases p <;> fin_cases i <;> fin_cases r <;> fin_cases j <;>
    norm_num [sourceRank, sourceRankVal, physicalBoxTraversal] at hv
  all_goals first
    | exact False.elim (by omega)
    | have hkl : k = l := Fin.ext (by omega)
      subst l
      rfl

theorem sourceRank_bijective (m : ℕ) : Function.Bijective (sourceRank m) := by
  have hc : Fintype.card (CrossingDart m) = Fintype.card (Fin (8 * m)) := by
    simp [CrossingDart, CrossingIndex]
    omega
  let e := Fintype.equivOfCardEq hc
  have hi : Function.Injective (sourceRank m ∘ e.symm) :=
    (sourceRank_injective m).comp e.symm.injective
  refine ⟨sourceRank_injective m, ?_⟩
  intro y
  obtain ⟨x, hx⟩ := Finite.surjective_of_injective hi y
  exact ⟨e.symm x, hx⟩

def sourceOrderEquiv (m : ℕ) : CrossingDart m ≃ Fin (8 * m) :=
  Equiv.ofBijective (sourceRank m) (sourceRank_bijective m)

@[simp] theorem sourceOrderEquiv_apply (m : ℕ) (d : CrossingDart m) :
    sourceOrderEquiv m d = sourceRank m d := rfl

/-- The rank order is the actual positive-clock order, not merely an abstract list. -/
theorem sourceClock_lt_iff_sourceRank_lt (m : ℕ) (d e : CrossingDart m) :
    dartClock m d < dartClock m e ↔ sourceRank m d < sourceRank m e := by
  rcases d with ⟨⟨p, k⟩, i⟩
  rcases e with ⟨⟨r, l⟩, j⟩
  have hk := k.isLt
  have hl := l.isLt
  have hkR : (k.val : ℝ) < 2 * (m : ℝ) := by exact_mod_cast hk
  have hlR : (l.val : ℝ) < 2 * (m : ℝ) := by exact_mod_cast hl
  have hk0 := Nat.cast_nonneg (α := ℝ) k.val
  have hl0 := Nat.cast_nonneg (α := ℝ) l.val
  have hsubk : ((2 * m - 1 - k.val : ℕ) : ℝ) = 2 * (m : ℝ) - 1 - k.val := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    push_cast
    ring
  have hsubl : ((2 * m - 1 - l.val : ℕ) : ℝ) = 2 * (m : ℝ) - 1 - l.val := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    push_cast
    ring
  rw [Fin.lt_def, ← Nat.cast_lt (α := ℝ)]
  fin_cases p <;> fin_cases i <;> fin_cases r <;> fin_cases j <;>
    norm_num [dartClock, sourceClock, traversalClock, physicalBoxTraversal,
      rootParameter, width, sourceRank, sourceRankVal, hsubk, hsubl,
      Nat.cast_add, Nat.cast_mul] <;>
    constructor <;> intro h <;> linarith

theorem sourceClock_le_iff_sourceRank_le (m : ℕ) (d e : CrossingDart m) :
    dartClock m d ≤ dartClock m e ↔ sourceRank m d ≤ sourceRank m e := by
  rw [← not_lt, ← not_lt, sourceClock_lt_iff_sourceRank_lt]

/-- Each rank denotes the literal actual Circle source, including all four blocks. -/
def rankedSourcePoint (m : ℕ) (j : Fin (8 * m)) : Circle :=
  dartPoint m ((sourceOrderEquiv m).symm j)

def rankedSourceClock (m : ℕ) (j : Fin (8 * m)) : ℝ :=
  dartClock m ((sourceOrderEquiv m).symm j)

theorem rankedSourceClock_strictMono (m : ℕ) : StrictMono (rankedSourceClock m) := by
  intro i j hij
  apply (sourceClock_lt_iff_sourceRank_lt m _ _).mpr
  change sourceOrderEquiv m ((sourceOrderEquiv m).symm i) <
    sourceOrderEquiv m ((sourceOrderEquiv m).symm j)
  simpa using hij

theorem rankedSourcePoint_injective (m : ℕ) : Function.Injective (rankedSourcePoint m) := by
  intro i j h
  have he := sourcePoint_injective m h
  have hq := congrArg (sourceOrderEquiv m) he
  simpa using hq

/-- Exactly the actual diagram's entire preimage set, in proved actual source order. -/
theorem actualDiagram_preimages_in_source_order (m : ℕ) :
    (actualDiagram m).crossingPreimages = range (rankedSourcePoint m) := by
  rw [actualDiagram_crossingPreimages]
  ext z
  constructor
  · rintro ⟨d, rfl⟩
    refine ⟨sourceOrderEquiv m d, ?_⟩
    change dartPoint m ((sourceOrderEquiv m).symm (sourceOrderEquiv m d)) = dartPoint m d
    rw [Equiv.symm_apply_apply]
  · rintro ⟨j, rfl⟩
    exact ⟨(sourceOrderEquiv m).symm j, rfl⟩

/-- Positive source successor, transported from the actual sorted clock ranks. -/
def sourceSuccessor (m : ℕ) : Equiv.Perm (CrossingDart m) :=
  ((sourceOrderEquiv m).trans (finRotate (8 * m))).trans (sourceOrderEquiv m).symm

/-- The other actual branch of the same physical crossing. -/
def crossingSwap (m : ℕ) : Equiv.Perm (CrossingDart m) where
  toFun d := (d.1, Fin.rev d.2)
  invFun d := (d.1, Fin.rev d.2)
  left_inv d := by simp
  right_inv d := by simp

@[simp] theorem crossingSwap_apply (m : ℕ) (d : CrossingDart m) :
    crossingSwap m d = (d.1, Fin.rev d.2) := rfl

/-- Advancing along the actual oriented source, then reconnecting its paired branch. -/
def seifertSuccessor (m : ℕ) : Equiv.Perm (CrossingDart m) :=
  (sourceSuccessor m).trans (crossingSwap m)

theorem sourceRank_successor (m : ℕ) (d : CrossingDart m) :
    sourceRank m (sourceSuccessor m d) = finRotate (8 * m) (sourceRank m d) := by
  change sourceOrderEquiv m (sourceSuccessor m d) = finRotate (8 * m) (sourceOrderEquiv m d)
  simp [sourceSuccessor]

private theorem finRotate_val (n : ℕ) (i : Fin n) :
    (finRotate n i).val = if i.val + 1 < n then i.val + 1 else 0 := by
  cases n with
  | zero => exact i.elim0
  | succ n =>
    rw [coe_finRotate]
    by_cases hi : i = Fin.last n
    · simp [hi]
    · have h := Fin.val_lt_last hi
      simp [hi, show i.val + 1 < n + 1 by omega]

/-- No actual crossing preimage occurs between consecutive positive source clocks. -/
def IsNextActualSource (m : ℕ) (d e : CrossingDart m) : Prop :=
  (dartClock m d < dartClock m e ∧
    ∀ a : CrossingDart m, dartClock m d < dartClock m a → dartClock m e ≤ dartClock m a) ∨
  (dartClock m e ≤ dartClock m d ∧
    (∀ a : CrossingDart m, dartClock m a ≤ dartClock m d) ∧
    ∀ a : CrossingDart m, dartClock m e ≤ dartClock m a)

theorem sourceSuccessor_is_actual (m : ℕ) (d : CrossingDart m) :
    IsNextActualSource m d (sourceSuccessor m d) := by
  have hs : (sourceRank m (sourceSuccessor m d)).val =
      if (sourceRank m d).val + 1 < 8 * m then (sourceRank m d).val + 1 else 0 := by
    rw [sourceRank_successor, finRotate_val]
  have hd := (sourceRank m d).isLt
  by_cases hnext : (sourceRank m d).val + 1 < 8 * m
  · simp only [hnext, ite_true] at hs
    left
    constructor
    · rw [sourceClock_lt_iff_sourceRank_lt]
      change (sourceRank m d).val < (sourceRank m (sourceSuccessor m d)).val
      omega
    · intro a ha
      rw [sourceClock_lt_iff_sourceRank_lt] at ha
      rw [sourceClock_le_iff_sourceRank_le]
      change (sourceRank m (sourceSuccessor m d)).val ≤ (sourceRank m a).val
      change (sourceRank m d).val < (sourceRank m a).val at ha
      omega
  · simp only [hnext, ite_false] at hs
    right
    constructor
    · rw [sourceClock_le_iff_sourceRank_le]
      change (sourceRank m (sourceSuccessor m d)).val ≤ (sourceRank m d).val
      omega
    · constructor
      · intro a
        rw [sourceClock_le_iff_sourceRank_le]
        have ha := (sourceRank m a).isLt
        change (sourceRank m a).val ≤ (sourceRank m d).val
        omega
      · intro a
        rw [sourceClock_le_iff_sourceRank_le]
        change (sourceRank m (sourceSuccessor m d)).val ≤ (sourceRank m a).val
        omega



@[simp] theorem crossingSwap_involutive (m : ℕ) (d : CrossingDart m) :
    crossingSwap m (crossingSwap m d) = d := by simp [crossingSwap_apply]

theorem dartPoint_swap_ne (m : ℕ) (d : CrossingDart m) :
    dartPoint m (crossingSwap m d) ≠ dartPoint m d := by
  rcases d with ⟨q, i⟩
  fin_cases i
  · simpa [dartPoint] using (sourcePoint_distinct m q).symm
  · simpa [dartPoint] using sourcePoint_distinct m q

theorem dartPoint_swap_xy (m : ℕ) (d : CrossingDart m) :
    (actualDiagram m).curve (dartPoint m (crossingSwap m d)) =
      (actualDiagram m).curve (dartPoint m d) := by
  rcases d with ⟨q, i⟩
  rw [actualDiagram_curve]
  change planarCurve m (dartPoint m (crossingSwap m (q, i))) = planarCurve m (dartPoint m (q, i))
  fin_cases i <;> simp [dartPoint]

/-- Actual incoming/outgoing rays picked by reconnect are on the same axial side. -/
theorem actualReconnect_same_axial_side (m : ℕ) (q : CrossingIndex m) (i : Fin 2) :
    0 < (-(DoubleTwistCrossingSigns.actualTangent m q i)) 0 *
      DoubleTwistCrossingSigns.actualTangent m q (Fin.rev i) 0 := by
  rw [DoubleTwistCrossingSigns.actualTangent_eq, DoubleTwistCrossingSigns.actualTangent_eq]
  rcases q with ⟨p, k⟩
  fin_cases p <;> fin_cases i <;>
    norm_num [physicalBoxTraversal, boxOrientation, TwistCrossings.planarTangent,
      Pi.smul_apply, smul_eq_mul]
  all_goals nlinarith [sq_pos_of_pos (DoubleTwistCrossingSigns.clockScale_pos m)]

/-- Reconnect is solved by the actual ranked source successor and actual paired branch. -/
theorem seifertSuccessor_eq_iff (m : ℕ) (d e : CrossingDart m) :
    seifertSuccessor m d = e ↔
      finRotate (8 * m) (sourceRank m d) = sourceRank m (crossingSwap m e) := by
  constructor
  · intro h
    have hs := congrArg (crossingSwap m) h
    change crossingSwap m (crossingSwap m (sourceSuccessor m d)) = crossingSwap m e at hs
    rw [crossingSwap_involutive] at hs
    have hr := congrArg (sourceRank m) hs
    rw [sourceRank_successor] at hr
    exact hr
  · intro h
    have hs : sourceSuccessor m d = crossingSwap m e :=
      sourceRank_injective m (by rw [sourceRank_successor]; exact h)
    change crossingSwap m (sourceSuccessor m d) = e
    rw [hs, crossingSwap_involutive]

def leftHalf (m : ℕ) (j : Fin (2 * m - 1)) : Fin (2 * m) :=
  ⟨j.val, by have hj := j.isLt; omega⟩

def rightHalf (m : ℕ) (j : Fin (2 * m - 1)) : Fin (2 * m) :=
  ⟨j.val + 1, by have hj := j.isLt; omega⟩

def smallKDart (m : ℕ) (j : Fin (2 * m - 1)) (b : Fin 2) : CrossingDart m :=
  if b = 0 then ((0, leftHalf m j), 0) else ((0, rightHalf m j), 1)

def smallLDart (m : ℕ) (j : Fin (2 * m - 1)) (b : Fin 2) : CrossingDart m :=
  if b = 0 then ((1, rightHalf m j), 0) else ((1, leftHalf m j), 1)

theorem smallK_seifertSuccessor (m : ℕ) (j : Fin (2 * m - 1)) (b : Fin 2) :
    seifertSuccessor m (smallKDart m j b) = smallKDart m j (Fin.rev b) := by
  have hj := j.isLt
  fin_cases b <;>
    apply (seifertSuccessor_eq_iff m _ _).mpr <;>
    apply Fin.ext <;>
    rw [finRotate_val] <;>
    norm_num [smallKDart, leftHalf, rightHalf, sourceRank, sourceRankVal,
      physicalBoxTraversal, crossingSwap_apply] <;>
    first | omega | (split_ifs <;> omega)

theorem smallL_seifertSuccessor (m : ℕ) (j : Fin (2 * m - 1)) (b : Fin 2) :
    seifertSuccessor m (smallLDart m j b) = smallLDart m j (Fin.rev b) := by
  have hj := j.isLt
  fin_cases b <;>
    apply (seifertSuccessor_eq_iff m _ _).mpr <;>
    apply Fin.ext <;>
    rw [finRotate_val] <;>
    norm_num [smallLDart, leftHalf, rightHalf, sourceRank, sourceRankVal,
      physicalBoxTraversal, crossingSwap_apply] <;>
    first | omega | (split_ifs <;> omega)

def zeroHalf (m : ℕ) (hm : 0 < m) : Fin (2 * m) := ⟨0, by omega⟩

def lastHalf (m : ℕ) (hm : 0 < m) : Fin (2 * m) := ⟨2 * m - 1, by omega⟩

/-- The four literal global-cycle darts in their actual reconnect order. -/
def globalDart (m : ℕ) (hm : 0 < m) (a : Fin 4) : CrossingDart m :=
  (![((0, lastHalf m hm), 0), ((1, lastHalf m hm), 1),
    ((0, zeroHalf m hm), 1), ((1, zeroHalf m hm), 0)] : Fin 4 → CrossingDart m) a

private theorem finRotate_four_eq (a : Fin 4) :
    finRotate 4 a = (![1, 2, 3, 0] : Fin 4 → Fin 4) a := by
  fin_cases a
  · exact finRotate_of_lt (n := 3) (k := 0) (by omega)
  · exact finRotate_of_lt (n := 3) (k := 1) (by omega)
  · exact finRotate_of_lt (n := 3) (k := 2) (by omega)
  · exact finRotate_last'
theorem global_seifertSuccessor (m : ℕ) (hm : 0 < m) (a : Fin 4) :
    seifertSuccessor m (globalDart m hm a) = globalDart m hm (finRotate 4 a) := by
  rw [finRotate_four_eq]
  fin_cases a <;>
    apply (seifertSuccessor_eq_iff m _ _).mpr <;>
    apply Fin.ext <;>
    rw [finRotate_val] <;>
    norm_num [globalDart, lastHalf, zeroHalf, sourceRank, sourceRankVal,
      physicalBoxTraversal, crossingSwap_apply] <;>
    first | omega | (split_ifs <;> omega)




/-- Explicit disjoint dart model: two-dart small cycles and one four-dart global cycle. -/
abbrev CycleDart (m : ℕ) : Type := ((Fin 2 × Fin (2 * m - 1)) × Fin 2) ⊕ Fin 4

abbrev CycleIndex (m : ℕ) : Type := Option (Fin 2 × Fin (2 * m - 1))

def dartCycleMap (m : ℕ) (hm : 0 < m) : CycleDart m → CrossingDart m
  | Sum.inl ((p, j), b) => if p = 0 then smallKDart m j b else smallLDart m j b
  | Sum.inr a => globalDart m hm a

private def natDartCode (m : ℕ) (d : CrossingDart m) : ℕ × ℕ × ℕ :=
  (d.1.1.val, d.1.2.val, d.2.val)

theorem dartCycleMap_injective (m : ℕ) (hm : 0 < m) : Function.Injective (dartCycleMap m hm) := by
  rintro (⟨⟨p, j⟩, b⟩ | a) (⟨⟨r, k⟩, c⟩ | g) h
  · have hj := j.isLt
    have hk := k.isLt
    have hv := congrArg (natDartCode m) h
    fin_cases p <;> fin_cases b <;> fin_cases r <;> fin_cases c <;>
      norm_num [natDartCode, dartCycleMap, smallKDart, smallLDart, leftHalf, rightHalf] at hv
    all_goals first
      | exact False.elim (by omega)
      | have hjk : j = k := Fin.ext (by omega)
        subst k
        rfl
  · have hj := j.isLt
    have hv := congrArg (natDartCode m) h
    exfalso
    fin_cases p <;> fin_cases b <;> fin_cases g <;>
      norm_num [natDartCode, dartCycleMap, smallKDart, smallLDart, leftHalf, rightHalf,
        globalDart, zeroHalf, lastHalf] at hv <;> omega
  · have hk := k.isLt
    have hv := congrArg (natDartCode m) h
    exfalso
    fin_cases a <;> fin_cases r <;> fin_cases c <;>
      norm_num [natDartCode, dartCycleMap, smallKDart, smallLDart, leftHalf, rightHalf,
        globalDart, zeroHalf, lastHalf] at hv <;> omega
  · have hv := congrArg (natDartCode m) h
    fin_cases a <;> fin_cases g <;>
      norm_num [natDartCode, dartCycleMap, globalDart, zeroHalf, lastHalf] at hv
    all_goals rfl

private theorem finite_bijective_of_card_eq {α β : Type*} [Fintype α] [Fintype β]
    (f : α → β) (hf : Function.Injective f) (hc : Fintype.card α = Fintype.card β) :
    Function.Bijective f := by
  let e := Fintype.equivOfCardEq hc
  have hi : Function.Injective (f ∘ e.symm) := hf.comp e.symm.injective
  refine ⟨hf, ?_⟩
  intro y
  obtain ⟨x, hx⟩ := Finite.surjective_of_injective hi y
  exact ⟨e.symm x, hx⟩

theorem dartCycleMap_bijective (m : ℕ) (hm : 0 < m) : Function.Bijective (dartCycleMap m hm) := by
  apply finite_bijective_of_card_eq _ (dartCycleMap_injective m hm)
  simp [CycleDart, CrossingDart, CrossingIndex]
  omega

def dartCycleEquiv (m : ℕ) (hm : 0 < m) : CycleDart m ≃ CrossingDart m :=
  Equiv.ofBijective (dartCycleMap m hm) (dartCycleMap_bijective m hm)

theorem dartCycleEquiv_apply (m : ℕ) (hm : 0 < m) (x : CycleDart m) :
    dartCycleEquiv m hm x = dartCycleMap m hm x := rfl

/-- Explicit rotation on each of the actual classified two/four-dart cycles. -/
def cycleSuccessor (m : ℕ) : Equiv.Perm (CycleDart m) :=
  Equiv.sumCongr (Equiv.prodCongr (Equiv.refl _) (finRotate 2)) (finRotate 4)

private theorem finRotate_two_eq_rev (b : Fin 2) : finRotate 2 b = Fin.rev b := by
  fin_cases b
  · exact finRotate_of_lt (n := 1) (k := 0) (by omega)
  · exact finRotate_last'

/-- The explicit cycle classification conjugates the actual source-and-pair reconnect. -/
theorem dartCycleEquiv_conjugacy (m : ℕ) (hm : 0 < m) (x : CycleDart m) :
    dartCycleEquiv m hm (cycleSuccessor m x) =
      seifertSuccessor m (dartCycleEquiv m hm x) := by
  rcases x with ⟨⟨p, j⟩, b⟩ | a
  · fin_cases p
    · change smallKDart m j (finRotate 2 b) = seifertSuccessor m (smallKDart m j b)
      rw [finRotate_two_eq_rev, smallK_seifertSuccessor]
    · change smallLDart m j (finRotate 2 b) = seifertSuccessor m (smallLDart m j b)
      rw [finRotate_two_eq_rev, smallL_seifertSuccessor]
  · simp [dartCycleEquiv_apply, cycleSuccessor, dartCycleMap, global_seifertSuccessor]

def cycleIndex (m : ℕ) : CycleDart m → CycleIndex m
  | Sum.inl (c, _) => some c
  | Sum.inr _ => none

@[simp] theorem cycleIndex_successor (m : ℕ) (x : CycleDart m) :
    cycleIndex m (cycleSuccessor m x) = cycleIndex m x := by
  cases x <;> rfl

def cycleRepresentative (m : ℕ) : CycleIndex m → CycleDart m
  | some c => Sum.inl (c, 0)
  | none => Sum.inr 0

@[simp] theorem cycleIndex_representative (m : ℕ) (c : CycleIndex m) :
    cycleIndex m (cycleRepresentative m c) = c := by cases c <;> rfl

/-- Label of the actual reconnect orbit, through the proved exhaustive dart equivalence. -/
def actualCycleLabel (m : ℕ) (hm : 0 < m) (d : CrossingDart m) : CycleIndex m :=
  cycleIndex m ((dartCycleEquiv m hm).symm d)

theorem actualCycleLabel_map (m : ℕ) (hm : 0 < m) (x : CycleDart m) :
    actualCycleLabel m hm (dartCycleMap m hm x) = cycleIndex m x := by
  change cycleIndex m ((dartCycleEquiv m hm).symm (dartCycleEquiv m hm x)) = _
  rw [Equiv.symm_apply_apply]

theorem actualCycleLabel_surjective (m : ℕ) (hm : 0 < m) : Function.Surjective (actualCycleLabel m hm) := by
  intro c
  refine ⟨dartCycleMap m hm (cycleRepresentative m c), ?_⟩
  rw [actualCycleLabel_map, cycleIndex_representative]

@[simp] theorem actualCycleLabel_successor (m : ℕ) (hm : 0 < m) (d : CrossingDart m) :
    actualCycleLabel m hm (seifertSuccessor m d) = actualCycleLabel m hm d := by
  obtain ⟨x, rfl⟩ := (dartCycleEquiv m hm).surjective d
  rw [← dartCycleEquiv_conjugacy]
  change actualCycleLabel m hm (dartCycleMap m hm (cycleSuccessor m x)) =
    actualCycleLabel m hm (dartCycleMap m hm x)
  rw [actualCycleLabel_map, actualCycleLabel_map, cycleIndex_successor]

theorem actualCycleLabel_smallK (m : ℕ) (hm : 0 < m) (j : Fin (2 * m - 1)) (b : Fin 2) :
    actualCycleLabel m hm (smallKDart m j b) = some (0, j) := by
  simpa [dartCycleMap, cycleIndex] using actualCycleLabel_map m hm (Sum.inl ((0, j), b))

theorem actualCycleLabel_smallL (m : ℕ) (hm : 0 < m) (j : Fin (2 * m - 1)) (b : Fin 2) :
    actualCycleLabel m hm (smallLDart m j b) = some (1, j) := by
  simpa [dartCycleMap, cycleIndex] using actualCycleLabel_map m hm (Sum.inl ((1, j), b))

theorem actualCycleLabel_global (m : ℕ) (hm : 0 < m) (a : Fin 4) :
    actualCycleLabel m hm (globalDart m hm a) = none := by
  exact actualCycleLabel_map m hm (Sum.inr a)



@[simp] theorem cycleIndex_iterate (m k : ℕ) (x : CycleDart m) :
    cycleIndex m ((cycleSuccessor m : CycleDart m → CycleDart m)^[k] x) = cycleIndex m x := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', cycleIndex_successor, ih]

theorem cycleOrbit_iff_index_eq (m : ℕ) (x y : CycleDart m) :
    (∃ k : ℕ, (cycleSuccessor m : CycleDart m → CycleDart m)^[k] x = y) ↔
      cycleIndex m x = cycleIndex m y := by
  constructor
  · rintro ⟨k, rfl⟩
    exact (cycleIndex_iterate m k x).symm
  · intro h
    rcases x with ⟨c, b⟩ | a
    · rcases y with ⟨d, g⟩ | z
      · change some c = some d at h
        have hcd := Option.some.inj h
        subst d
        fin_cases b <;> fin_cases g
        all_goals first
          | exact ⟨0, rfl⟩
          | refine ⟨1, ?_⟩
            simp [cycleSuccessor]
      · simp [cycleIndex] at h
    · rcases y with ⟨d, g⟩ | z
      · simp [cycleIndex] at h
      · fin_cases a <;> fin_cases z
        all_goals solve
          | exact ⟨0, rfl⟩
          | refine ⟨1, ?_⟩
            norm_num [Function.iterate_succ_apply', cycleSuccessor, finRotate_four_eq]
          | refine ⟨2, ?_⟩
            norm_num [Function.iterate_succ_apply', cycleSuccessor, finRotate_four_eq]
          | refine ⟨3, ?_⟩
            norm_num [Function.iterate_succ_apply', cycleSuccessor, finRotate_four_eq]

/-- Every iteration is transported by the proved actual source reconnect conjugacy. -/
theorem dartCycleEquiv_iterate (m : ℕ) (hm : 0 < m) (k : ℕ) (x : CycleDart m) :
    dartCycleEquiv m hm ((cycleSuccessor m : CycleDart m → CycleDart m)^[k] x) =
      (seifertSuccessor m : CrossingDart m → CrossingDart m)^[k] (dartCycleEquiv m hm x) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', dartCycleEquiv_conjugacy, ih]

/-- Actual forward permutation orbit of the source-and-paired-branch reconnect. -/
def SameSeifertOrbit (m : ℕ) (d e : CrossingDart m) : Prop :=
  ∃ k : ℕ, (seifertSuccessor m : CrossingDart m → CrossingDart m)^[k] d = e

@[simp] theorem actualCycleLabel_iterate (m : ℕ) (hm : 0 < m) (k : ℕ) (d : CrossingDart m) :
    actualCycleLabel m hm ((seifertSuccessor m : CrossingDart m → CrossingDart m)^[k] d) =
      actualCycleLabel m hm d := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', actualCycleLabel_successor, ih]

/-- Equality of labels is exactly the actual permutation orbit relation. -/
theorem actualCycleLabel_eq_iff_sameOrbit (m : ℕ) (hm : 0 < m) (d e : CrossingDart m) :
    actualCycleLabel m hm d = actualCycleLabel m hm e ↔ SameSeifertOrbit m d e := by
  constructor
  · intro h
    let x := (dartCycleEquiv m hm).symm d
    let y := (dartCycleEquiv m hm).symm e
    have hxy : cycleIndex m x = cycleIndex m y := h
    obtain ⟨k, hk⟩ := (cycleOrbit_iff_index_eq m x y).mpr hxy
    refine ⟨k, ?_⟩
    calc
      (seifertSuccessor m : CrossingDart m → CrossingDart m)^[k] d =
          (seifertSuccessor m : CrossingDart m → CrossingDart m)^[k] (dartCycleEquiv m hm x) := by
            dsimp only [x]; rw [Equiv.apply_symm_apply]
      _ = dartCycleEquiv m hm ((cycleSuccessor m : CycleDart m → CycleDart m)^[k] x) :=
        (dartCycleEquiv_iterate m hm k x).symm
      _ = dartCycleEquiv m hm y := congrArg (dartCycleEquiv m hm) hk
      _ = e := by dsimp only [y]; rw [Equiv.apply_symm_apply]
  · rintro ⟨k, rfl⟩
    exact (actualCycleLabel_iterate m hm k d).symm

/-- The kernel relation is proved above to be the actual reconnect orbit relation. -/
def seifertOrbitSetoid (m : ℕ) (hm : 0 < m) : Setoid (CrossingDart m) :=
  Setoid.ker (actualCycleLabel m hm)

abbrev SeifertOrbits (m : ℕ) (hm : 0 < m) : Type := Quotient (seifertOrbitSetoid m hm)

theorem seifertOrbitSetoid_iff (m : ℕ) (hm : 0 < m) (d e : CrossingDart m) :
    (seifertOrbitSetoid m hm).r d e ↔ SameSeifertOrbit m d e :=
  actualCycleLabel_eq_iff_sameOrbit m hm d e

def orbitToCycleIndex (m : ℕ) (hm : 0 < m) : SeifertOrbits m hm → CycleIndex m :=
  Quotient.lift (actualCycleLabel m hm) (fun _ _ h => h)

theorem orbitToCycleIndex_bijective (m : ℕ) (hm : 0 < m) :
    Function.Bijective (orbitToCycleIndex m hm) := by
  constructor
  · intro x y h
    induction x using Quotient.inductionOn with
    | h d =>
      induction y using Quotient.inductionOn with
      | h e => exact Quotient.sound h
  · intro c
    obtain ⟨d, hd⟩ := actualCycleLabel_surjective m hm c
    exact ⟨Quotient.mk _ d, hd⟩

/-- Actual orbit classes are explicitly equivalent to one global and the small K/L cycles. -/
def orbitCycleEquiv (m : ℕ) (hm : 0 < m) : SeifertOrbits m hm ≃ CycleIndex m :=
  Equiv.ofBijective (orbitToCycleIndex m hm) (orbitToCycleIndex_bijective m hm)

theorem seifertOrbits_finite (m : ℕ) (hm : 0 < m) : Finite (SeifertOrbits m hm) := inferInstance

/-- Number of actual source-reconnect orbits; no surface or genus is defined here. -/
def seifertCycleCount (m : ℕ) (hm : 0 < m) : ℕ := Nat.card (SeifertOrbits m hm)

theorem seifertCycleCount_eq (m : ℕ) (hm : 0 < m) : seifertCycleCount m hm = 4 * m - 1 := by
  rw [seifertCycleCount, Nat.card_congr (orbitCycleEquiv m hm), Nat.card_eq_fintype_card]
  simp [CycleIndex]
  omega

end KnotHolonomy.Family.DoubleTwistSeifertPermutation
