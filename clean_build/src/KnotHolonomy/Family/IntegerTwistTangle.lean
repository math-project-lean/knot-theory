import KnotHolonomy.Family.SmoothTwistBox
import KnotHolonomy.Family.TwistCrossings
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Basic

/-!
# Independent signed horizontal integer-tangle words

A word is a finite list of increasing or decreasing elementary half-turns.
Its phase is computed from the word and the actual smooth transition function.
The actual two strands use the existing generic spatial graph embedding.

The frame is x right, y up, and larger z over. At the elementary midpoint,
a decreasing phase has the rising diagonal over and an increasing phase has
the falling diagonal over. No named Conway convention is assigned.

This constructs open collared two-strand tangles, not a closed knot, rational
quarter-turn, numerator closure, or knot-family classification. The constant
decreasing word of length 2m is proved to have exactly the frozen fullPhase m;
no actualKnot or actualDiagram is used as a defining alias.
-/

noncomputable section
open Set Function Topology
open scoped Manifold ContDiff BigOperators
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

namespace KnotHolonomy.Family.IntegerTwistTangle

open SmoothTwistBox

/-- The sign of the phase change in one elementary half-turn. -/
inductive HalfTurn
  | decreasing
  | increasing
  deriving DecidableEq

namespace HalfTurn

/-- The signed number of half-turns, without a named crossing convention. -/
def count : HalfTurn → ℤ
  | decreasing => -1
  | increasing => 1

/-- The real coefficient in the explicit elementary phase. -/
def coefficient : HalfTurn → ℝ
  | decreasing => -1
  | increasing => 1

theorem coefficient_eq_cast (a : HalfTurn) : coefficient a = (count a : ℝ) := by
  cases a <;> norm_num [coefficient, count]

theorem coefficient_sq (a : HalfTurn) : coefficient a ^ 2 = 1 := by
  cases a <;> norm_num [coefficient]

end HalfTurn

/-- A finite ordered word of independently specified elementary half-turns. -/
abbrev Word (n : ℕ) := Fin n → HalfTurn

/-- Repeating one chosen elementary half-turn. -/
def constantWord (n : ℕ) (a : HalfTurn) : Word n := fun _ => a

/-- A one-cell elementary word. -/
def singletonWord (a : HalfTurn) : Word 1 := constantWord 1 a

/-- Concatenate actual finite word data in source order. -/
def append {n k : ℕ} (u : Word n) (v : Word k) : Word (n + k) := Fin.append u v

/-- Signed half-turn count of the actual word. -/
def signedCount {n : ℕ} (w : Word n) : ℤ := ∑ j : Fin n, HalfTurn.count (w j)

/-- Total angle after all word cells have completed. -/
def totalAngle {n : ℕ} (w : Word n) : ℝ := Real.pi * (signedCount w : ℝ)

/-- The actual smooth phase of the independent finite word. -/
def phase {n : ℕ} (w : Word n) (s : ℝ) : ℝ :=
  Real.pi * ∑ j : Fin n,
    HalfTurn.coefficient (w j) * Real.smoothTransition (s - (j.val : ℝ))

/-- Every finite signed word gives a genuinely smooth phase. -/
theorem phase_smooth {n : ℕ} (w : Word n) : ContDiff ℝ ∞ (phase w) := by
  unfold phase
  apply contDiff_const.mul
  apply ContDiff.sum
  intro j _
  exact contDiff_const.mul (Real.smoothTransition.contDiff.comp
    (contDiff_id.sub contDiff_const))

@[simp] theorem phase_empty (w : Word 0) (s : ℝ) : phase w s = 0 := by
  simp [phase]

@[simp] theorem phase_singletonWord (a : HalfTurn) (s : ℝ) :
    phase (singletonWord a) s =
      Real.pi * HalfTurn.coefficient a * Real.smoothTransition s := by
  simp [phase, singletonWord, constantWord, mul_assoc]

/-- Concatenation means the exact sum of the first phase and the source-shifted second phase. -/
theorem phase_append {n k : ℕ} (u : Word n) (v : Word k) (s : ℝ) :
    phase (append u v) s = phase u s + phase v (s - (n : ℝ)) := by
  unfold phase append
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right, Fin.val_castAdd, Fin.val_natAdd, Nat.cast_add]
  have hshift : ∀ j : Fin k,
      s - ((n : ℝ) + (j.val : ℝ)) = s - (n : ℝ) - (j.val : ℝ) := by
    intro j
    ring
  simp only [hshift, mul_add]

/-- The count of concatenated words is the sum of their actual integer counts. -/
theorem signedCount_append {n k : ℕ} (u : Word n) (v : Word k) :
    signedCount (append u v) = signedCount u + signedCount v := by
  simp only [signedCount, append, Fin.sum_univ_add, Fin.append_left, Fin.append_right]

/-- An entire initial half-line has zero phase. -/
theorem phase_left_collar {n : ℕ} (w : Word n) {s : ℝ} (hs : s ≤ 0) :
    phase w s = 0 := by
  unfold phase
  have hzero : ∀ j : Fin n, Real.smoothTransition (s - (j.val : ℝ)) = 0 := by
    intro j
    apply Real.smoothTransition.zero_of_nonpos
    linarith [Nat.cast_nonneg (α := ℝ) j.val]
  simp only [hzero, mul_zero, Finset.sum_const_zero]

/-- The whole final half-line has the exact total signed half-turn angle. -/
theorem phase_right_collar {n : ℕ} (w : Word n) {s : ℝ} (hs : (n : ℝ) ≤ s) :
    phase w s = totalAngle w := by
  unfold phase totalAngle signedCount
  have hone : ∀ j : Fin n, Real.smoothTransition (s - (j.val : ℝ)) = 1 := by
    intro j
    apply Real.smoothTransition.one_of_one_le
    have hj : (j.val : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast j.isLt
    linarith
  simp only [hone, mul_one, HalfTurn.coefficient_eq_cast, Int.cast_sum]

/-- Before the second word starts, concatenation literally equals the first phase. -/
theorem phase_append_first_region {n k : ℕ} (u : Word n) (v : Word k)
    {s : ℝ} (hs : s ≤ (n : ℝ)) :
    phase (append u v) s = phase u s := by
  rw [phase_append, phase_left_collar v (by linarith), add_zero]

/-- The second region starts in the actual endpoint frame of the completed first word. -/
theorem phase_append_second_region {n k : ℕ} (u : Word n) (v : Word k)
    {s : ℝ} (hs : (n : ℝ) ≤ s) :
    phase (append u v) s = totalAngle u + phase v (s - (n : ℝ)) := by
  rw [phase_append, phase_right_collar u hs]

/-- Concrete two-strand spatial map generated from the independent word. -/
def tangle {n : ℕ} (w : Word n) (i : Fin 2) (s : ℝ) : Space :=
  strand (phase w) i s

@[simp] theorem tangle_axial {n : ℕ} (w : Word n) (i : Fin 2) (s : ℝ) :
    tangle w i s 0 = s := rfl

theorem tangle_smooth {n : ℕ} (w : Word n) (i : Fin 2) :
    ContDiff ℝ ∞ (tangle w i) := strand_smooth (phase_smooth w) i

/-- Both generated strands are disjoint actual embedded graphs, including the collars. -/
theorem tangle_union_injective {n : ℕ} (w : Word n) :
    Injective (fun p : Fin 2 × ℝ => tangle w p.1 p.2) :=
  strand_union_injective (phase w)

theorem tangle_isEmbedding {n : ℕ} (w : Word n) (i : Fin 2) :
    IsEmbedding (tangle w i) := strand_isEmbedding (phase_smooth w) i

theorem tangle_isImmersion {n : ℕ} (w : Word n) (i : Fin 2) :
    Manifold.IsImmersion 𝓘(ℝ, ℝ) 𝓘(ℝ, Space) ∞ (tangle w i) :=
  strand_isImmersion (phase_smooth w) i

/-- Actual smooth strand embedding obtained from the word-generated phase. -/
def tangleEmbedding {n : ℕ} (w : Word n) (i : Fin 2) :
    TauCeti.SmoothEmbedding 𝓘(ℝ, ℝ) 𝓘(ℝ, Space) ∞ ℝ Space :=
  strandEmbedding (phase_smooth w) i

@[simp] theorem tangleEmbedding_apply {n : ℕ} (w : Word n) (i : Fin 2) (s : ℝ) :
    tangleEmbedding w i s = tangle w i s := rfl

/-- Exact straight initial attachment collar. -/
theorem tangle_left_collar {n : ℕ} (w : Word n) (i : Fin 2)
    {s : ℝ} (hs : s ≤ 0) :
    tangle w i s = ![s, strandSign i, 0] := by
  simp [tangle, strand, phase_left_collar w hs]

/-- Exact straight final collar with the actual word endpoint sign. -/
theorem tangle_right_collar {n : ℕ} (w : Word n) (i : Fin 2)
    {s : ℝ} (hs : (n : ℝ) ≤ s) :
    tangle w i s = ![s, strandSign i * (-1 : ℝ) ^ signedCount w, 0] := by
  rw [tangle, strand, phase_right_collar w hs]
  have hcos : Real.cos (totalAngle w) = (-1 : ℝ) ^ signedCount w := by
    rw [totalAngle, mul_comm, Real.cos_int_mul_pi]
  have hsin : Real.sin (totalAngle w) = 0 := by
    rw [totalAngle, mul_comm, Real.sin_int_mul_pi]
  simp only [hcos, hsin, mul_zero]

/-- Actual second-block composition uses the completed first word's endpoint angle. -/
theorem tangle_append_second_region {n k : ℕ} (u : Word n) (v : Word k)
    (i : Fin 2) {s : ℝ} (hs : (n : ℝ) ≤ s) :
    tangle (append u v) i s =
      ![s, strandSign i * Real.cos (totalAngle u + phase v (s - (n : ℝ))),
        strandSign i * Real.sin (totalAngle u + phase v (s - (n : ℝ)))] := by
  rw [tangle, strand, phase_append_second_region u v hs]

/-- The elementary midpoint angle is computed from the actual smooth transition. -/
theorem phase_singletonWord_midpoint (a : HalfTurn) :
    phase (singletonWord a) (1 / 2) = Real.pi * HalfTurn.coefficient a / 2 := by
  rw [phase_singletonWord, (TwistCrossings.smoothTransition_midpoint_iff (1 / 2)).mpr rfl]
  ring

/-- The exact elementary crossing heights fix the physical over branch. -/
theorem tangle_singletonWord_midpoint (a : HalfTurn) (i : Fin 2) :
    tangle (singletonWord a) i (1 / 2) =
      ![1 / 2, 0, strandSign i * HalfTurn.coefficient a] := by
  rw [tangle, strand, phase_singletonWord_midpoint]
  cases a <;> simp [HalfTurn.coefficient, neg_div]

/-- Extending a constant word by one cell genuinely adds the next elementary phase. -/
theorem phase_constantWord_succ (n : ℕ) (a : HalfTurn) (s : ℝ) :
    phase (constantWord (n + 1) a) s =
      phase (constantWord n a) s +
        Real.pi * HalfTurn.coefficient a * Real.smoothTransition (s - (n : ℝ)) := by
  simp only [phase, constantWord, Fin.sum_univ_castSucc, Fin.val_castSucc, Fin.val_last]
  ring

/-- The independent even constant-decreasing word. -/
def decreasingWord (m : ℕ) : Word (2 * m) := constantWord (2 * m) .decreasing

/-- The independent word's phase is literally the frozen generic two-cell schedule. -/
theorem phase_decreasingWord_eq_fullPhase (m : ℕ) :
    phase (decreasingWord m) = fullPhase m := by
  funext s
  unfold decreasingWord
  induction m with
  | zero => simp [phase, constantWord, fullPhase, pairPhase]
  | succ m ih =>
    have hlen : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
    rw [hlen, phase_constantWord_succ, phase_constantWord_succ, ih]
    simp only [fullPhase, pairPhase_succ, HalfTurn.coefficient, Nat.cast_add,
      Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    ring

/-- This equality is between actual open spatial maps, not named knot constructors. -/
theorem tangle_decreasingWord_eq (m : ℕ) (i : Fin 2) (s : ℝ) :
    tangle (decreasingWord m) i s = strand (fullPhase m) i s := by
  rw [tangle, phase_decreasingWord_eq_fullPhase]

/-- Actual endpoint labels are preserved by this even decreasing word. -/
theorem tangle_decreasingWord_right_collar (m : ℕ) (i : Fin 2)
    {s : ℝ} (hs : 2 * (m : ℝ) ≤ s) :
    tangle (decreasingWord m) i s = ![s, strandSign i, 0] := by
  rw [tangle_decreasingWord_eq]
  exact full_strand_right_collar m i hs

end KnotHolonomy.Family.IntegerTwistTangle
