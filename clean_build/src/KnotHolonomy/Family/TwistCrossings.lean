import KnotHolonomy.Family.SmoothTwistBox
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Data.Set.Card
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

/-!
# Exact crossings of the actual smooth open double-twist tangle

The step midpoint and derivative are computed from Mathlib's actual smooth
transition function. No monotonicity, crossing list, finite-crossing property,
or height-order assertion is supplied as an assumption. The sources imported
from SmoothTwistBox remain frozen. Closed source-circle attachments and the
C-family identification are separate tasks.
-/

noncomputable section
open Set Function Filter Topology
open scoped Manifold ContDiff BigOperators
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

namespace KnotHolonomy.Family.TwistCrossings
open SmoothTwistBox

/-- The actual smooth transition attains one half only at its midpoint. -/
theorem smoothTransition_midpoint_iff (u : ℝ) :
    Real.smoothTransition u = 1 / 2 ↔ u = 1 / 2 := by
  constructor
  · intro hu
    have hpos : 0 < u := by
      by_contra h
      have hz := Real.smoothTransition.zero_of_nonpos (le_of_not_gt h)
      linarith
    have hlt : u < 1 := by
      by_contra h
      have ho := Real.smoothTransition.one_of_one_le (le_of_not_gt h)
      linarith
    have hp := Real.smoothTransition.pos_denom u
    have heq : expNegInvGlue u = expNegInvGlue (1 - u) := by
      rw [Real.smoothTransition, div_eq_iff hp.ne'] at hu
      linarith
    have hu0 : ¬u ≤ 0 := not_le.mpr hpos
    have hv0 : ¬1 - u ≤ 0 := by linarith
    simp only [expNegInvGlue, hu0, hv0, ite_false] at heq
    have hinv : u⁻¹ = (1 - u)⁻¹ := neg_injective (Real.exp_injective heq)
    have huv : u = 1 - u := inv_injective hinv
    linarith
  · intro hu
    subst u
    unfold Real.smoothTransition
    have he : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
    rw [he]
    have hn : expNegInvGlue (1 / 2 : ℝ) ≠ 0 :=
      (expNegInvGlue.pos_of_pos (by norm_num)).ne'
    field_simp
    ring

/-- The actual derivative of the transition at its unique middle level is 2. -/
theorem hasDerivAt_smoothTransition_midpoint :
    HasDerivAt Real.smoothTransition 2 (1 / 2) := by
  have hg (x : ℝ) : HasDerivAt expNegInvGlue
      (x⁻¹ ^ 2 * expNegInvGlue x) x := by
    simpa using expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul (1 : Polynomial ℝ) x
  have hf : HasDerivAt expNegInvGlue (4 * expNegInvGlue (1 / 2)) (1 / 2) := by
    convert hg (1 / 2) using 1; norm_num
  have hv : HasDerivAt (fun x : ℝ => expNegInvGlue (1 - x))
      (-4 * expNegInvGlue (1 / 2)) (1 / 2) := by
    convert (hg (1 - 1 / 2)).comp (1 / 2)
      ((hasDerivAt_const (1 / 2) 1).sub (hasDerivAt_id (1 / 2))) using 1 <;> norm_num [Function.comp_def]
  have hn : expNegInvGlue (1 / 2 : ℝ) ≠ 0 :=
    (expNegInvGlue.pos_of_pos (by norm_num)).ne'
  have hd := hf.div (hf.add hv) ((Real.smoothTransition.pos_denom (1 / 2)).ne')
  convert hd using 1
  · rfl
  · norm_num
    field_simp
    ring

/-- A single half-cell has exactly one cosine zero, at its actual midpoint. -/
theorem cos_smoothTransition_zero_iff (u : ℝ) :
    Real.cos (Real.pi * Real.smoothTransition u) = 0 ↔ u = 1 / 2 := by
  constructor
  · intro hz
    have ha : Real.pi * Real.smoothTransition u ∈ Icc 0 Real.pi := by
      constructor
      · exact mul_nonneg Real.pi_pos.le (Real.smoothTransition.nonneg u)
      · nlinarith [Real.pi_pos, Real.smoothTransition.le_one u]
    have hb : Real.pi / 2 ∈ Icc 0 Real.pi := by
      constructor <;> linarith [Real.pi_pos]
    have he : Real.pi * Real.smoothTransition u = Real.pi / 2 :=
      Real.injOn_cos ha hb (hz.trans Real.cos_pi_div_two.symm)
    apply (smoothTransition_midpoint_iff u).mp
    nlinarith [Real.pi_pos]
  · intro hu
    rw [(smoothTransition_midpoint_iff u).mpr hu]
    rw [show Real.pi * (1 / 2 : ℝ) = Real.pi / 2 by ring]
    exact Real.cos_pi_div_two

/-- A pair of half-cells has precisely the two middle crossings. -/
theorem cos_pair_zero_iff (u : ℝ) :
    Real.cos (-Real.pi * (Real.smoothTransition u + Real.smoothTransition (u - 1))) = 0 ↔
      u = 1 / 2 ∨ u = 3 / 2 := by
  by_cases hu : u ≤ 1
  · have hz : Real.smoothTransition (u - 1) = 0 :=
      Real.smoothTransition.zero_of_nonpos (by linarith)
    rw [hz, add_zero, neg_mul, Real.cos_neg, cos_smoothTransition_zero_iff]
    constructor
    · exact Or.inl
    · rintro (h | h)
      · exact h
      · linarith
  · have ho : Real.smoothTransition u = 1 :=
      Real.smoothTransition.one_of_one_le (le_of_lt (not_le.mp hu))
    rw [ho]
    have he : -Real.pi * (1 + Real.smoothTransition (u - 1)) =
        -(Real.pi + Real.pi * Real.smoothTransition (u - 1)) := by ring
    rw [he, Real.cos_neg, Real.cos_add]
    simp only [Real.cos_pi, Real.sin_pi, zero_mul, sub_zero, neg_one_mul, neg_eq_zero]
    rw [cos_smoothTransition_zero_iff]
    constructor
    · intro h; right; linarith
    · rintro (h | h)
      · linarith
      · linarith

/-- The actual finite phase on one pair of cells, including both boundaries. -/
theorem pairPhase_on_pair (m : ℕ) (a b : ℝ) (j : Fin m) (u : ℝ)
    (hu : u ∈ Icc 0 2) :
    pairPhase m a b (2 * (j.val : ℝ) + u) =
      Real.pi * (j.val : ℝ) * (a + b) +
        Real.pi * (a * Real.smoothTransition u + b * Real.smoothTransition (u - 1)) := by
  induction m with
  | zero => exact Fin.elim0 j
  | succ m ihm =>
    rw [pairPhase_succ]
    by_cases hj : j.val < m
    · let j' : Fin m := ⟨j.val, hj⟩
      have hb : (j.val : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hj
      have h₀ : Real.smoothTransition (2 * (j.val : ℝ) + u - 2 * (m : ℝ)) = 0 :=
        Real.smoothTransition.zero_of_nonpos (by linarith [hu.2])
      have h₁ : Real.smoothTransition (2 * (j.val : ℝ) + u - (2 * (m : ℝ) + 1)) = 0 :=
        Real.smoothTransition.zero_of_nonpos (by linarith [hu.2])
      rw [h₀, h₁]
      simpa only [mul_zero, zero_add, add_zero] using ihm j'
    · have hjm : j.val = m := by omega
      rw [hjm]
      rw [pairPhase_right_collar m a b (by linarith [hu.1])]
      have h₀ : 2 * (m : ℝ) + u - 2 * (m : ℝ) = u := by ring
      have h₁ : 2 * (m : ℝ) + u - (2 * (m : ℝ) + 1) = u - 1 := by ring
      rw [h₀, h₁]

/-- Crossings may be named by a pair index and which half-cell is used. -/
def crossingParameter (m : ℕ) (q : Fin m × Fin 2) : ℝ :=
  2 * (q.1.val : ℝ) + (q.2.val : ℝ) + 1 / 2



/-- Full phase on a pair, with all completed pairs accounted for explicitly. -/
theorem fullPhase_on_pair (m : ℕ) (j : Fin m) (u : ℝ) (hu : u ∈ Icc 0 2) :
    fullPhase m (2 * (j.val : ℝ) + u) = -(j.val : ℝ) * (2 * Real.pi) -
      Real.pi * (Real.smoothTransition u + Real.smoothTransition (u - 1)) := by
  rw [fullPhase, pairPhase_on_pair m (-1) (-1) j u hu]
  ring

theorem cancelledPhase_on_pair (m : ℕ) (j : Fin m) (u : ℝ) (hu : u ∈ Icc 0 2) :
    cancelledPhase m (2 * (j.val : ℝ) + u) =
      -Real.pi * Real.smoothTransition u + Real.pi * Real.smoothTransition (u - 1) := by
  rw [cancelledPhase, pairPhase_on_pair m (-1) 1 j u hu]
  ring

/-- After removing completed full turns, the actual cosine roots on each pair. -/
theorem cos_fullPhase_on_pair_zero_iff (m : ℕ) (j : Fin m) (u : ℝ) (hu : u ∈ Icc 0 2) :
    Real.cos (fullPhase m (2 * (j.val : ℝ) + u)) = 0 ↔ u = 1 / 2 ∨ u = 3 / 2 := by
  rw [fullPhase_on_pair m j u hu]
  have he : -(j.val : ℝ) * (2 * Real.pi) -
      Real.pi * (Real.smoothTransition u + Real.smoothTransition (u - 1)) =
      -Real.pi * (Real.smoothTransition u + Real.smoothTransition (u - 1)) -
      (j.val : ℝ) * (2 * Real.pi) := by ring
  rw [he, Real.cos_sub_nat_mul_two_pi]
  exact cos_pair_zero_iff u

/-- Every actual root is in the interior of the finite axial tangle. -/
theorem fullPhase_cos_root_bounds (m : ℕ) (s : ℝ)
    (hz : Real.cos (fullPhase m s) = 0) : 0 < s ∧ s < 2 * (m : ℝ) := by
  constructor
  · by_contra hn
    have hs : s ≤ 0 := le_of_not_gt hn
    have hp : fullPhase m s = 0 := pairPhase_left_collar m (-1) (-1) hs
    rw [hp, Real.cos_zero] at hz
    norm_num at hz
  · by_contra hn
    have hs : 2 * (m : ℝ) ≤ s := le_of_not_gt hn
    have hp : fullPhase m s = -((m : ℝ) * (2 * Real.pi)) := by
      rw [fullPhase, pairPhase_right_collar m (-1) (-1) hs]
      ring
    rw [hp, Real.cos_neg, Real.cos_nat_mul_two_pi] at hz
    norm_num at hz

/-- Exact global root list: one root in each of the 2m unit half-cells. -/
theorem cos_fullPhase_zero_iff_pair (m : ℕ) (s : ℝ) :
    Real.cos (fullPhase m s) = 0 ↔ ∃ q : Fin m × Fin 2, s = crossingParameter m q := by
  constructor
  · intro hz
    obtain ⟨hs0, hsm⟩ := fullPhase_cos_root_bounds m s hz
    let n : ℕ := ⌊s / 2⌋₊
    have hn : n < m := (Nat.floor_lt (by linarith : 0 ≤ s / 2)).mpr (by linarith)
    let j : Fin m := ⟨n, hn⟩
    let u : ℝ := s - 2 * (n : ℝ)
    have hlo := Nat.floor_le (by linarith : 0 ≤ s / 2)
    have hhi := Nat.lt_floor_add_one (s / 2)
    change (n : ℝ) ≤ s / 2 at hlo
    change s / 2 < (n : ℝ) + 1 at hhi
    have hu : u ∈ Icc 0 2 := by dsimp [u]; constructor <;> linarith
    have he : s = 2 * (j.val : ℝ) + u := by dsimp [j, u]; ring
    rw [he] at hz
    rcases (cos_fullPhase_on_pair_zero_iff m j u hu).mp hz with h | h
    · refine ⟨(j, 0), ?_⟩
      rw [he, h]
      simp [crossingParameter]
    · refine ⟨(j, 1), ?_⟩
      rw [he, h]
      simp only [crossingParameter, Fin.val_one, Nat.cast_one]
      ring
  · rintro ⟨⟨j, b⟩, rfl⟩
    fin_cases b
    · have h := (cos_fullPhase_on_pair_zero_iff m j (1 / 2) (by norm_num)).mpr (Or.inl rfl)
      simpa [crossingParameter] using h
    · have h := (cos_fullPhase_on_pair_zero_iff m j (3 / 2) (by norm_num)).mpr (Or.inr rfl)
      have he : crossingParameter m (j, 1) = 2 * (j.val : ℝ) + 3 / 2 := by
        dsimp [crossingParameter]; norm_num; ring
      change Real.cos (fullPhase m (crossingParameter m (j, 1))) = 0
      rw [he]
      exact h

/-- The pair naming is an actual injection; roots cannot be counted twice. -/
theorem crossingParameter_injective (m : ℕ) : Injective (crossingParameter m) := by
  rintro ⟨j, b⟩ ⟨k, c⟩ h
  have hreal : ((2 * j.val + b.val : ℕ) : ℝ) = ((2 * k.val + c.val : ℕ) : ℝ) := by
    dsimp [crossingParameter] at h
    push_cast
    linarith
  have hnat : 2 * j.val + b.val = 2 * k.val + c.val := by exact_mod_cast hreal
  have hb := b.isLt
  have hc := c.isLt
  apply Prod.ext
  · change j = k
    apply Fin.ext; omega
  · change b = c
    apply Fin.ext; omega

/-- Flatten the actual pair/cell name to the usual index k<2m. -/
def halfIndex (m : ℕ) (q : Fin m × Fin 2) : Fin (2 * m) :=
  ⟨2 * q.1.val + q.2.val, by have h₁ := q.1.isLt; have h₂ := q.2.isLt; omega⟩

/-- Every usual half-cell index has an explicit pair/cell decomposition. -/
def pairOfHalfIndex (m : ℕ) (k : Fin (2 * m)) : Fin m × Fin 2 :=
  (⟨k.val / 2, by have hk := k.isLt; omega⟩, ⟨k.val % 2, by omega⟩)

theorem halfIndex_pairOfHalfIndex (m : ℕ) (k : Fin (2 * m)) :
    halfIndex m (pairOfHalfIndex m k) = k := by
  apply Fin.ext
  dsimp [halfIndex, pairOfHalfIndex]
  omega

theorem crossingParameter_halfIndex (m : ℕ) (q : Fin m × Fin 2) :
    crossingParameter m q = ((halfIndex m q).val : ℝ) + 1 / 2 := by
  dsimp [crossingParameter, halfIndex]
  push_cast
  ring

/-- The exact standard 2m crossing parameters, derived from the coordinate equation. -/
theorem cos_fullPhase_zero_iff (m : ℕ) (s : ℝ) :
    Real.cos (fullPhase m s) = 0 ↔ ∃ k : Fin (2 * m), s = (k.val : ℝ) + 1 / 2 := by
  rw [cos_fullPhase_zero_iff_pair]
  constructor
  · rintro ⟨q, hq⟩
    exact ⟨halfIndex m q, hq.trans (crossingParameter_halfIndex m q)⟩
  · rintro ⟨k, hk⟩
    refine ⟨pairOfHalfIndex m k, ?_⟩
    rw [crossingParameter_halfIndex, halfIndex_pairOfHalfIndex]
    exact hk

theorem rootSet_eq_range (m : ℕ) :
    {s : ℝ | Real.cos (fullPhase m s) = 0} = range (crossingParameter m) := by
  ext s
  simpa only [mem_ofPred_eq, mem_range, eq_comm] using cos_fullPhase_zero_iff_pair m s

/-- Finiteness is proved from the actual complete root list. -/
theorem rootSet_finite (m : ℕ) : {s : ℝ | Real.cos (fullPhase m s) = 0}.Finite := by
  rw [rootSet_eq_range]
  exact finite_range _

/-- The actual root set has exactly 2m elements. -/
theorem rootSet_ncard (m : ℕ) : {s : ℝ | Real.cos (fullPhase m s) = 0}.ncard = 2 * m := by
  rw [rootSet_eq_range, ← image_univ, ncard_image_of_injective _ (crossingParameter_injective m)]
  simp only [ncard_univ, Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fin]
  omega



/-- The exact full phase on either unit half-cell of a pair. -/
theorem fullPhase_on_half (m : ℕ) (j : Fin m) (b : Fin 2) (u : ℝ)
    (hu : u ∈ Icc 0 1) :
    fullPhase m (2 * (j.val : ℝ) + (b.val : ℝ) + u) =
      -(j.val : ℝ) * (2 * Real.pi) - Real.pi * (b.val : ℝ) -
        Real.pi * Real.smoothTransition u := by
  fin_cases b
  · have hp := fullPhase_on_pair m j u (show u ∈ Icc 0 2 from ⟨hu.1, by linarith [hu.2]⟩)
    have hz : Real.smoothTransition (u - 1) = 0 :=
      Real.smoothTransition.zero_of_nonpos (by linarith [hu.2])
    rw [hz, add_zero] at hp
    simpa only [Fin.val_zero, Nat.cast_zero, add_zero, mul_zero, sub_zero] using hp
  · have hp := fullPhase_on_pair m j (1 + u) (show 1 + u ∈ Icc 0 2 from
      ⟨by linarith [hu.1], by linarith [hu.2]⟩)
    have ho : Real.smoothTransition (1 + u) = 1 :=
      Real.smoothTransition.one_of_one_le (by linarith [hu.1])
    have he : (1 : ℝ) + u - 1 = u := by ring
    rw [ho, he] at hp
    norm_num only
    rw [show 2 * (j.val : ℝ) + 1 + u = 2 * (j.val : ℝ) + (1 + u) by ring, hp]; ring

/-- The canceled phase has opposite angular speeds in the two half-cells. -/
theorem cancelledPhase_on_half (m : ℕ) (j : Fin m) (b : Fin 2) (u : ℝ)
    (hu : u ∈ Icc 0 1) :
    cancelledPhase m (2 * (j.val : ℝ) + (b.val : ℝ) + u) =
      -Real.pi * (b.val : ℝ) + Real.pi * (2 * (b.val : ℝ) - 1) * Real.smoothTransition u := by
  fin_cases b
  · have hp := cancelledPhase_on_pair m j u (show u ∈ Icc 0 2 from ⟨hu.1, by linarith [hu.2]⟩)
    have hz : Real.smoothTransition (u - 1) = 0 :=
      Real.smoothTransition.zero_of_nonpos (by linarith [hu.2])
    rw [hz] at hp
    norm_num only
    simp only [add_zero, mul_zero] at hp ⊢
    rw [hp]
    ring
  · have hp := cancelledPhase_on_pair m j (1 + u) (show 1 + u ∈ Icc 0 2 from
      ⟨by linarith [hu.1], by linarith [hu.2]⟩)
    have ho : Real.smoothTransition (1 + u) = 1 :=
      Real.smoothTransition.one_of_one_le (by linarith [hu.1])
    have he : (1 : ℝ) + u - 1 = u := by ring
    rw [ho, he] at hp
    norm_num only
    rw [show 2 * (j.val : ℝ) + 1 + u = 2 * (j.val : ℝ) + (1 + u) by ring, hp]; ring

theorem fullPhase_at_crossing (m : ℕ) (q : Fin m × Fin 2) :
    fullPhase m (crossingParameter m q) =
      -(q.1.val : ℝ) * (2 * Real.pi) - Real.pi * (q.2.val : ℝ) - Real.pi / 2 := by
  have hp := fullPhase_on_half m q.1 q.2 (1 / 2) (by norm_num)
  rw [(smoothTransition_midpoint_iff (1 / 2)).mpr rfl] at hp
  change fullPhase m (2 * (q.1.val : ℝ) + (q.2.val : ℝ) + 1 / 2) = _
  rw [hp]
  ring

theorem cancelledPhase_at_crossing (m : ℕ) (q : Fin m × Fin 2) :
    cancelledPhase m (crossingParameter m q) = -Real.pi / 2 := by
  have hp := cancelledPhase_on_half m q.1 q.2 (1 / 2) (by norm_num)
  rw [(smoothTransition_midpoint_iff (1 / 2)).mpr rfl] at hp
  change cancelledPhase m (2 * (q.1.val : ℝ) + (q.2.val : ℝ) + 1 / 2) = _
  rw [hp]
  ring

/-- The actual full-phase heights alternate sign across consecutive cells. -/
theorem sin_fullPhase_crossing (m : ℕ) (q : Fin m × Fin 2) :
    Real.sin (fullPhase m (crossingParameter m q)) = 2 * (q.2.val : ℝ) - 1 := by
  rw [fullPhase_at_crossing]
  rcases q with ⟨j, b⟩
  fin_cases b
  · norm_num only
    simp only [mul_zero, sub_zero]
    rw [show -(j.val : ℝ) * (2 * Real.pi) - Real.pi / 2 =
      -Real.pi / 2 - (j.val : ℝ) * (2 * Real.pi) by ring]
    rw [Real.sin_sub_nat_mul_two_pi]
    simp [neg_div]
  · norm_num only
    simp only [mul_one]
    rw [show -(j.val : ℝ) * (2 * Real.pi) - Real.pi - Real.pi / 2 =
      (-Real.pi / 2 - Real.pi) - (j.val : ℝ) * (2 * Real.pi) by ring]
    rw [Real.sin_sub_nat_mul_two_pi, Real.sin_sub_pi]
    simp [neg_div]

theorem sin_cancelledPhase_crossing (m : ℕ) (q : Fin m × Fin 2) :
    Real.sin (cancelledPhase m (crossingParameter m q)) = -1 := by
  rw [cancelledPhase_at_crossing]
  simp [neg_div]

/-- The actual angular derivative at every crossing is -2*pi. -/
theorem fullPhase_hasDerivAt_crossing (m : ℕ) (q : Fin m × Fin 2) :
    HasDerivAt (fullPhase m) (-2 * Real.pi) (crossingParameter m q) := by
  let c : ℝ := 2 * (q.1.val : ℝ) + (q.2.val : ℝ)
  let r : ℝ := crossingParameter m q
  have he : r - c = 1 / 2 := by dsimp [r, c, crossingParameter]; ring
  have hh : HasDerivAt Real.smoothTransition 2 (r - c) := by
    rw [he]
    exact hasDerivAt_smoothTransition_midpoint
  have hs : HasDerivAt (fun s : ℝ => Real.smoothTransition (s - c)) 2 r := by
    convert hh.comp r ((hasDerivAt_id r).sub_const c) using 1
    · rfl
    · norm_num
  have hd : HasDerivAt (fun s : ℝ =>
      -(q.1.val : ℝ) * (2 * Real.pi) - Real.pi * (q.2.val : ℝ) -
        Real.pi * Real.smoothTransition (s - c)) (-2 * Real.pi) r := by
    convert (hasDerivAt_const r
      (-(q.1.val : ℝ) * (2 * Real.pi) - Real.pi * (q.2.val : ℝ))).sub
        (hs.const_mul Real.pi) using 1; ring
  apply hd.congr_of_eventuallyEq
  have hr : r ∈ Ioo c (c + 1) := by constructor <;> linarith [he]
  filter_upwards [isOpen_Ioo.mem_nhds hr] with s hsc
  have hu : s - c ∈ Icc 0 1 := by constructor <;> linarith [hsc.1, hsc.2]
  have hp := fullPhase_on_half m q.1 q.2 (s - c) hu
  have harg : 2 * (q.1.val : ℝ) + (q.2.val : ℝ) + (s - c) = s := by dsimp [c]; ring
  rw [harg] at hp
  exact hp

/-- A tangent vector computed from the actual planar coordinate derivative. -/
def planarTangent (m : ℕ) (q : Fin m × Fin 2) (i : Fin 2) :
    KnotHolonomy.Unknotting.DiagramEquivalence.Plane :=
  ![1, 2 * Real.pi * strandSign i * (2 * (q.2.val : ℝ) - 1)]

theorem planarStrand_hasDerivAt_crossing (m : ℕ) (q : Fin m × Fin 2) (i : Fin 2) :
    HasDerivAt (planarStrand (fullPhase m) i) (planarTangent m q i) (crossingParameter m q) := by
  apply hasDerivAt_pi.mpr
  intro l
  fin_cases l
  · exact hasDerivAt_id _
  · change HasDerivAt (fun s : ℝ => strandSign i * Real.cos (fullPhase m s))
      (2 * Real.pi * strandSign i * (2 * (q.2.val : ℝ) - 1)) (crossingParameter m q)
    convert ((Real.hasDerivAt_cos (fullPhase m (crossingParameter m q))).comp
      (crossingParameter m q) (fullPhase_hasDerivAt_crossing m q)).const_mul
      (strandSign i) using 1
    · rfl
    · rw [sin_fullPhase_crossing]
      ring

theorem deriv_planarStrand_crossing (m : ℕ) (q : Fin m × Fin 2) (i : Fin 2) :
    deriv (planarStrand (fullPhase m) i) (crossingParameter m q) = planarTangent m q i :=
  (planarStrand_hasDerivAt_crossing m q i).deriv

private theorem graph_tangents_independent (w : ℝ) (hw : w ≠ 0) :
    LinearIndependent ℝ ![(![1, w] : Fin 2 → ℝ), ![1, -w]] := by
  apply linearIndependent_fin2.mpr
  constructor
  · change (![1, -w] : Fin 2 → ℝ) ≠ 0
    intro h
    have h0 := congrFun h 0
    norm_num at h0
  · intro a h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    change a * 1 = 1 at h0
    change a * (-w) = w at h1
    apply hw
    nlinarith

/-- The two actual planar branch tangents at every listed crossing are transverse. -/
theorem crossing_transverse (m : ℕ) (q : Fin m × Fin 2) :
    LinearIndependent ℝ ![
      deriv (planarStrand (fullPhase m) 0) (crossingParameter m q),
      deriv (planarStrand (fullPhase m) 1) (crossingParameter m q)] := by
  rw [deriv_planarStrand_crossing, deriv_planarStrand_crossing]
  have hw : 2 * Real.pi * (2 * (q.2.val : ℝ) - 1) ≠ 0 := by
    rcases q with ⟨j, b⟩
    fin_cases b <;> norm_num [Real.pi_ne_zero]
  simpa only [planarTangent, strandSign_zero, strandSign_one, mul_one, mul_neg_one,
    neg_mul, mul_assoc] using graph_tangents_independent
      (2 * Real.pi * (2 * (q.2.val : ℝ) - 1)) hw

/-- Full heights are genuinely -epsilon,+epsilon in the two half-cells. -/
theorem full_height_crossing (m : ℕ) (q : Fin m × Fin 2) (i : Fin 2) :
    strand (fullPhase m) i (crossingParameter m q) 2 =
      strandSign i * (2 * (q.2.val : ℝ) - 1) := by
  change strandSign i * Real.sin (fullPhase m (crossingParameter m q)) = _
  rw [sin_fullPhase_crossing]

/-- The canceled height is genuinely -epsilon at both crossings. -/
theorem cancelled_height_crossing (m : ℕ) (q : Fin m × Fin 2) (i : Fin 2) :
    strand (cancelledPhase m) i (crossingParameter m q) 2 = -strandSign i := by
  change strandSign i * Real.sin (cancelledPhase m (crossingParameter m q)) = _
  rw [sin_cancelledPhase_crossing]
  ring

/-- Actual over-order of the two actual spatial strands at a source position. -/
def overAt (φ : ℝ → ℝ) (s : ℝ) : Bool :=
  decide (strand φ 0 s 2 > strand φ 1 s 2)

theorem full_over_crossing (m : ℕ) (q : Fin m × Fin 2) :
    overAt (fullPhase m) (crossingParameter m q) = decide (q.2 = 1) := by
  unfold overAt
  rw [full_height_crossing, full_height_crossing, strandSign_zero, strandSign_one]
  rcases q with ⟨j, b⟩
  fin_cases b <;> norm_num

theorem cancelled_over_crossing (m : ℕ) (q : Fin m × Fin 2) :
    overAt (cancelledPhase m) (crossingParameter m q) = false := by
  unfold overAt
  rw [cancelled_height_crossing, cancelled_height_crossing, strandSign_zero, strandSign_one]
  norm_num

/-- The true over/under order changes precisely at the second, odd-indexed cells. -/
theorem crossing_order_changed_iff (m : ℕ) (q : Fin m × Fin 2) :
    overAt (fullPhase m) (crossingParameter m q) ≠
      overAt (cancelledPhase m) (crossingParameter m q) ↔ q.2 = 1 := by
  rw [full_over_crossing, cancelled_over_crossing]
  simp



/-- Every actual projected collision between the two labels is one of the
listed crossings, with equal axial parameters. -/
theorem actual_planar_crossing_iff (m : ℕ) (i j : Fin 2) (hij : i ≠ j) (s t : ℝ) :
    planarStrand (fullPhase m) i s = planarStrand (fullPhase m) j t ↔
      s = t ∧ ∃ k : Fin (2 * m), s = (k.val : ℝ) + 1 / 2 := by
  rw [planarStrand_crossing_iff _ i j hij s t, cos_fullPhase_zero_iff]

/-- The actual crossing roots where the full/canceled over-orders differ. -/
def changedRootSet (m : ℕ) : Set ℝ :=
  {s | Real.cos (fullPhase m s) = 0 ∧ overAt (fullPhase m) s ≠ overAt (cancelledPhase m) s}

/-- Exactly the m odd-indexed half-cells change the true height order. -/
theorem changedRootSet_eq_range (m : ℕ) :
    changedRootSet m = range (fun j : Fin m => crossingParameter m (j, 1)) := by
  ext s
  constructor
  · rintro ⟨hz, hs⟩
    obtain ⟨⟨j, b⟩, he⟩ := (cos_fullPhase_zero_iff_pair m s).mp hz
    rw [he] at hs
    have hb := (crossing_order_changed_iff m (j, b)).mp hs
    change b = 1 at hb
    subst b
    exact ⟨j, he.symm⟩
  · rintro ⟨j, rfl⟩
    exact ⟨(cos_fullPhase_zero_iff_pair m _).mpr ⟨(j, 1), rfl⟩,
      (crossing_order_changed_iff m (j, 1)).mpr rfl⟩

theorem odd_crossingParameter_injective (m : ℕ) :
    Injective (fun j : Fin m => crossingParameter m (j, 1)) := by
  intro j k h
  exact congrArg Prod.fst ((crossingParameter_injective m) h)

theorem changedRootSet_finite (m : ℕ) : (changedRootSet m).Finite := by
  rw [changedRootSet_eq_range]
  exact finite_range _

/-- The number of actual over-order changes is precisely m. -/
theorem changedRootSet_ncard (m : ℕ) : (changedRootSet m).ncard = m := by
  rw [changedRootSet_eq_range, ← image_univ,
    ncard_image_of_injective _ (odd_crossingParameter_injective m)]
  simp only [ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- The selected second cells have exactly the usual odd indices 2j+1. -/
theorem odd_halfIndex (m : ℕ) (j : Fin m) :
    (halfIndex m (j, 1)).val = 2 * j.val + 1 := rfl





/-- Cancellation retains the same actual transverse planar tangents. -/
theorem cancelled_crossing_transverse (m : ℕ) (q : Fin m × Fin 2) :
    LinearIndependent ℝ ![
      deriv (planarStrand (cancelledPhase m) 0) (crossingParameter m q),
      deriv (planarStrand (cancelledPhase m) 1) (crossingParameter m q)] := by
  rw [← full_planarStrand_eq_cancelled m 0, ← full_planarStrand_eq_cancelled m 1]
  exact crossing_transverse m q

end KnotHolonomy.Family.TwistCrossings

