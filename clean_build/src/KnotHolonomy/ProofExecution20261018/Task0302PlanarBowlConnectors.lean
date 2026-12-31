import KnotHolonomy.ProofExecution20261018.Task0302BowlVerticalFlattening

/-!
# Explicit separated Bowl-side connector paths in the actual planar carrier

The five straight legs are constructed in the original five-cell carrier and
then passed through the actual corner homeomorphism.  Their endpoints are the
original physical-one port axes.  A rectangle-level function separates every
two distinct width parameters.  This construction uses no selected Bowl
contraction and makes no smooth annulus or framing assertion.
-/

noncomputable section
set_option autoImplicit false
open Set Function Topology

namespace KnotHolonomy.ProofExecution20261018.Task0302.PlanarBowlConnectors

open KnotHolonomy.Geometry KnotHolonomy.Family
open KnotHolonomy.Unknotting.DiagramEquivalence
open SmoothTwistBox DoubleTwistLayout DoubleTwistCrossingIndex
open DoubleTwistSeifertOuterPlanarCarrier DoubleTwistSeifertNegativeBowl
open DoubleTwistSeifertCarrierEndTrimming
open DoubleTwistSeifertGlobalPortSources (portGraph)
open BowlSlitBinding BowlVerticalFlattening

-- Use the existing homeomorphism through its proved interface.  Unification
-- must not expand its eight nested geometric homeomorphisms.
attribute [local irreducible] cornerComposition

local notation "P" => Fin 2 → ℝ
local notation "E3" => Fin 3 → ℝ

private def ramp (t : ℝ) : ℝ := max 0 (min 1 t)

private theorem ramp_nonpos (t : ℝ) (ht : t ≤ 0) : ramp t = 0 := by
  rw [ramp, min_eq_right (by linarith), max_eq_left ht]

private theorem ramp_one_le (t : ℝ) (ht : 1 ≤ t) : ramp t = 1 := by
  rw [ramp, min_eq_left ht, max_eq_right (by norm_num)]

private theorem ramp_mem (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : ramp t = t := by
  rw [ramp, min_eq_right ht.2, max_eq_right ht.1]

private def left (y : ℝ) : ℝ := 2 + y
private def right (m : ℕ) (y : ℝ) : ℝ := 2 * width m + 13 / 2 - y
private def low (y : ℝ) : ℝ := y - 2
private def high (y : ℝ) : ℝ := 2 - y

private def run (m : ℕ) (hm : 0 < m) (s y : ℝ) : P :=
  ![lLeft m hm (low y) + (left y - lLeft m hm (low y)) * ramp s +
      (right m y - left y) * ramp (s - 2) +
      (lRight m hm (low y) - right m y) * ramp (s - 4),
    low y + (high y - low y) * ramp (s - 1) +
      (low y - high y) * ramp (s - 3)]

private theorem run_zero (m : ℕ) (hm : 0 < m) (y : ℝ) :
    run m hm 0 y = ![lLeft m hm (low y), low y] := by
  ext i
  fin_cases i <;> norm_num [run, ramp]

private theorem run_five (m : ℕ) (hm : 0 < m) (y : ℝ) :
    run m hm 5 y = ![lRight m hm (low y), low y] := by
  ext i
  fin_cases i <;> norm_num [run, ramp]

private theorem run_leg0 (m : ℕ) (hm : 0 < m) (s y : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
    run m hm s y =
      ![lLeft m hm (low y) + (left y - lLeft m hm (low y)) * s, low y] := by
  simp only [run, ramp_mem s hs, ramp_nonpos (s - 1) (by linarith [hs.2]),
    ramp_nonpos (s - 2) (by linarith [hs.2]), ramp_nonpos (s - 3) (by linarith [hs.2]),
    ramp_nonpos (s - 4) (by linarith [hs.2]), mul_zero, add_zero]

private theorem run_leg1 (m : ℕ) (hm : 0 < m) (s y : ℝ) (hs : s ∈ Icc (1 : ℝ) 2) :
    run m hm s y = ![left y, low y + (high y - low y) * (s - 1)] := by
  rw [run, ramp_one_le s hs.1, ramp_mem (s - 1) ⟨by linarith [hs.1], by linarith [hs.2]⟩,
    ramp_nonpos (s - 2) (by linarith [hs.2]), ramp_nonpos (s - 3) (by linarith [hs.2]),
    ramp_nonpos (s - 4) (by linarith [hs.2])]
  ext i
  fin_cases i <;> simp

private theorem run_leg2 (m : ℕ) (hm : 0 < m) (s y : ℝ) (hs : s ∈ Icc (2 : ℝ) 3) :
    run m hm s y = ![left y + (right m y - left y) * (s - 2), high y] := by
  rw [run, ramp_one_le s (by linarith [hs.1]), ramp_one_le (s - 1) (by linarith [hs.1]),
    ramp_mem (s - 2) ⟨by linarith [hs.1], by linarith [hs.2]⟩,
    ramp_nonpos (s - 3) (by linarith [hs.2]), ramp_nonpos (s - 4) (by linarith [hs.2])]
  ext i
  fin_cases i <;> simp

private theorem run_leg3 (m : ℕ) (hm : 0 < m) (s y : ℝ) (hs : s ∈ Icc (3 : ℝ) 4) :
    run m hm s y = ![right m y, high y + (low y - high y) * (s - 3)] := by
  rw [run, ramp_one_le s (by linarith [hs.1]), ramp_one_le (s - 1) (by linarith [hs.1]),
    ramp_one_le (s - 2) (by linarith [hs.1]),
    ramp_mem (s - 3) ⟨by linarith [hs.1], by linarith [hs.2]⟩,
    ramp_nonpos (s - 4) (by linarith [hs.2])]
  ext i
  fin_cases i <;> simp

private theorem run_leg4 (m : ℕ) (hm : 0 < m) (s y : ℝ) (hs : s ∈ Icc (4 : ℝ) 5) :
    run m hm s y =
      ![right m y + (lRight m hm (low y) - right m y) * (s - 4), low y] := by
  rw [run, ramp_one_le s (by linarith [hs.1]), ramp_one_le (s - 1) (by linarith [hs.1]),
    ramp_one_le (s - 2) (by linarith [hs.1]), ramp_one_le (s - 3) (by linarith [hs.1]),
    ramp_mem (s - 4) ⟨by linarith [hs.1], by linarith [hs.2]⟩]
  ext i
  fin_cases i <;> simp

private theorem affine_mem_Icc (a b l u t : ℝ) (ha : a ∈ Icc l u)
    (hb : b ∈ Icc l u) (ht : t ∈ Icc (0 : ℝ) 1) : a + (b - a) * t ∈ Icc l u := by
  constructor
  · nlinarith [mul_nonneg (sub_nonneg.mpr ha.1) (sub_nonneg.mpr ht.2),
      mul_nonneg (sub_nonneg.mpr hb.1) ht.1]
  · nlinarith [mul_nonneg (sub_nonneg.mpr ha.2) (sub_nonneg.mpr ht.2),
      mul_nonneg (sub_nonneg.mpr hb.2) ht.1]

variable (m : ℕ) (hm : 0 < m)

private theorem width_bounds (y : ℝ) (hy : |y| ≤ slitHalfWidth m hm) :
    -(1 / 2 : ℝ) ≤ y ∧ y ≤ 1 / 2 := by
  exact abs_le.mp (hy.trans (min_le_left _ _))

private theorem actual_axis_bounds (y : ℝ) (hy : |y| ≤ slitHalfWidth m hm) :
    left y ≤ lLeft m hm (low y) ∧
      lLeft m hm (low y) ≤ lRight m hm (low y) ∧
      lRight m hm (low y) ≤ right m y ∧ low y ≤ high y := by
  have hb := width_bounds m hm y hy
  have hL := firstInverse_bounds (gap (firstR m hm) (low y + 2))
  have hR := lastInverse_bounds m (gap (lastR m hm) (low y + 2))
  dsimp [low] at hL hR
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hW : width m = 2 * (m : ℝ) + 2 := rfl
  dsimp [left, right, low, high, lLeft, lRight]
  constructor
  · linarith [hL.1]
  constructor
  · exact (sub_pos.mp (l_width_pos m hm (low y))).le
  constructor <;> linarith [hR.2]

private def fiveSides (y : ℝ) (p : P) : Prop :=
  (p 1 = low y ∧ p 0 ∈ Icc (left y) (lLeft m hm (low y))) ∨
  (p 0 = left y ∧ p 1 ∈ Icc (low y) (high y)) ∨
  (p 1 = high y ∧ p 0 ∈ Icc (left y) (right m y)) ∨
  (p 0 = right m y ∧ p 1 ∈ Icc (low y) (high y)) ∨
  (p 1 = low y ∧ p 0 ∈ Icc (lRight m hm (low y)) (right m y))

private theorem run_fiveSides (s y : ℝ) (hs : s ∈ Icc (0 : ℝ) 5)
    (hy : |y| ≤ slitHalfWidth m hm) : fiveSides m hm y (run m hm s y) := by
  have hb := actual_axis_bounds m hm y hy
  by_cases h1 : s ≤ 1
  · rw [run_leg0 m hm s y ⟨hs.1, h1⟩]
    exact Or.inl ⟨rfl, affine_mem_Icc _ _ _ _ _ ⟨hb.1, le_rfl⟩ ⟨le_rfl, hb.1⟩ ⟨hs.1, h1⟩⟩
  by_cases h2 : s ≤ 2
  · rw [run_leg1 m hm s y ⟨by linarith, h2⟩]
    exact Or.inr (Or.inl ⟨rfl, affine_mem_Icc _ _ _ _ _ ⟨le_rfl, hb.2.2.2⟩
      ⟨hb.2.2.2, le_rfl⟩ ⟨by linarith, by linarith⟩⟩)
  by_cases h3 : s ≤ 3
  · rw [run_leg2 m hm s y ⟨by linarith, h3⟩]
    have hLR := hb.1.trans (hb.2.1.trans hb.2.2.1)
    exact Or.inr (Or.inr (Or.inl ⟨rfl, affine_mem_Icc _ _ _ _ _ ⟨le_rfl, hLR⟩
      ⟨hLR, le_rfl⟩ ⟨by linarith, by linarith⟩⟩))
  by_cases h4 : s ≤ 4
  · rw [run_leg3 m hm s y ⟨by linarith, h4⟩]
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, affine_mem_Icc _ _ _ _ _
      ⟨hb.2.2.2, le_rfl⟩ ⟨le_rfl, hb.2.2.2⟩ ⟨by linarith, by linarith⟩⟩)))
  · rw [run_leg4 m hm s y ⟨by linarith, hs.2⟩]
    exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, affine_mem_Icc _ _ _ _ _
      ⟨hb.2.2.1, le_rfl⟩ ⟨le_rfl, hb.2.2.1⟩ ⟨by linarith, by linarith [hs.2]⟩⟩)))

private theorem left_column_mem (y v : ℝ) (hy : |y| ≤ slitHalfWidth m hm)
    (hv : v ∈ Icc (low y) (high y)) : ![left y, v] ∈ unroundedCarrier m hm := by
  have hb := width_bounds m hm y hy
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hW : width m = 2 * (m : ℝ) + 2 := rfl
  have hL := firstInverse_bounds (gap (firstR m hm) v)
  have hR := lastInverse_bounds m (gap (lastR m hm) v)
  have hLL := firstInverse_bounds (gap (firstR m hm) (v + 2))
  dsimp [left, low, high] at *
  by_cases hvlow : v ≤ -1
  · apply Or.inl ∘ Or.inr
    change v ∈ Icc (-3 : ℝ) (-1) ∧ -2 ≤ 2 + y ∧ 2 + y ≤ lLeft m hm v
    dsimp [lLeft]
    exact ⟨⟨by linarith [hv.1], hvlow⟩, by linarith, by linarith [hLL.1]⟩
  by_cases hvtop : 1 ≤ v
  · apply Or.inl ∘ Or.inl ∘ Or.inl ∘ Or.inl
    change v ∈ Icc (1 : ℝ) 4 ∧ -3 ≤ 2 + y ∧ 2 + y ≤ 2 * width m + 7
    exact ⟨⟨hvtop, by linarith [hv.2]⟩, by linarith, by linarith⟩
  · apply Or.inl ∘ Or.inl ∘ Or.inl ∘ Or.inr
    change v ∈ Icc (-1 : ℝ) 1 ∧ kLeft m hm v ≤ 2 + y ∧ 2 + y ≤ kRight m hm v
    dsimp [kLeft, kRight]
    exact ⟨⟨by linarith, by linarith⟩, by linarith [hL.2], by linarith [hR.1]⟩

private theorem right_column_mem (y v : ℝ) (hy : |y| ≤ slitHalfWidth m hm)
    (hv : v ∈ Icc (low y) (high y)) : ![right m y, v] ∈ unroundedCarrier m hm := by
  have hb := width_bounds m hm y hy
  have hW : width m = 2 * (m : ℝ) + 2 := rfl
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hR := lastInverse_bounds m (gap (lastR m hm) (v + 2))
  dsimp [right, low, high] at *
  by_cases hvlow : v ≤ -1
  · apply Or.inr
    change v ∈ Icc (-3 : ℝ) (-1) ∧ lRight m hm v ≤ 2 * width m + 13 / 2 - y ∧
      2 * width m + 13 / 2 - y ≤ 2 * width m + 7
    dsimp [lRight]
    exact ⟨⟨by linarith [hv.1], hvlow⟩, by linarith [hR.2], by linarith⟩
  by_cases hvtop : 1 ≤ v
  · apply Or.inl ∘ Or.inl ∘ Or.inl ∘ Or.inl
    change v ∈ Icc (1 : ℝ) 4 ∧ -3 ≤ 2 * width m + 13 / 2 - y ∧
      2 * width m + 13 / 2 - y ≤ 2 * width m + 7
    exact ⟨⟨hvtop, by linarith [hv.2]⟩, by linarith, by linarith⟩
  · apply Or.inl ∘ Or.inl ∘ Or.inr
    change v ∈ Icc (-1 : ℝ) 1 ∧ 2 * width m + 6 ≤ 2 * width m + 13 / 2 - y ∧
      2 * width m + 13 / 2 - y ≤ 2 * width m + 7
    exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

private theorem fiveSides_mem (y : ℝ) (hy : |y| ≤ slitHalfWidth m hm)
    (p : P) (hp : fiveSides m hm y p) : p ∈ unroundedCarrier m hm := by
  have hb := width_bounds m hm y hy
  have hW : width m = 2 * (m : ℝ) + 2 := rfl
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hpvec : p = ![p 0, p 1] := by ext i; fin_cases i <;> rfl
  rcases hp with h | h | h | h | h
  · apply Or.inl ∘ Or.inr
    change p 1 ∈ Icc (-3 : ℝ) (-1) ∧ -2 ≤ p 0 ∧ p 0 ≤ lLeft m hm (p 1)
    rw [h.1]
    exact ⟨⟨by dsimp [low]; linarith, by dsimp [low]; linarith⟩,
      by have := h.2.1; dsimp [left] at this; linarith, h.2.2⟩
  · rw [hpvec, h.1]
    exact left_column_mem m hm y (p 1) hy h.2
  · apply Or.inl ∘ Or.inl ∘ Or.inl ∘ Or.inl
    change p 1 ∈ Icc (1 : ℝ) 4 ∧ -3 ≤ p 0 ∧ p 0 ≤ 2 * width m + 7
    rw [h.1]
    exact ⟨⟨by dsimp [high]; linarith, by dsimp [high]; linarith⟩,
      by have := h.2.1; dsimp [left] at this; linarith,
      by have := h.2.2; dsimp [right] at this; linarith⟩
  · rw [hpvec, h.1]
    exact right_column_mem m hm y (p 1) hy h.2
  · apply Or.inr
    change p 1 ∈ Icc (-3 : ℝ) (-1) ∧ lRight m hm (p 1) ≤ p 0 ∧ p 0 ≤ 2 * width m + 7
    rw [h.1]
    exact ⟨⟨by dsimp [low]; linarith, by dsimp [low]; linarith⟩, h.2.1,
      by have := h.2.2; dsimp [right] at this; linarith⟩

private def rectangleLevel (p : P) : ℝ :=
  min (p 0 - 2) (min (2 * width m + 13 / 2 - p 0) (min (2 - p 1) (p 1 + 2)))

private theorem rectangleLevel_of_fiveSides (y : ℝ) (hy : |y| ≤ slitHalfWidth m hm)
    (p : P) (hp : fiveSides m hm y p) : rectangleLevel m p = y := by
  have ha := actual_axis_bounds m hm y hy
  have hb : left y ≤ p 0 ∧ p 0 ≤ right m y ∧ low y ≤ p 1 ∧ p 1 ≤ high y := by
    rcases hp with h | h | h | h | h
    · exact ⟨h.2.1, h.2.2.trans (ha.2.1.trans ha.2.2.1), h.1.symm.le, h.1.le.trans ha.2.2.2⟩
    · exact ⟨h.1.symm.le, h.1.le.trans (ha.1.trans (ha.2.1.trans ha.2.2.1)), h.2.1, h.2.2⟩
    · exact ⟨h.2.1, h.2.2, ha.2.2.2.trans h.1.symm.le, h.1.le⟩
    · exact ⟨(ha.1.trans (ha.2.1.trans ha.2.2.1)).trans h.1.symm.le, h.1.le, h.2.1, h.2.2⟩
    · exact ⟨(ha.1.trans ha.2.1).trans h.2.1, h.2.2, h.1.symm.le, h.1.le.trans ha.2.2.2⟩
  have hlow : y ≤ rectangleLevel m p := by
    dsimp [rectangleLevel]
    refine le_min ?_ (le_min ?_ (le_min ?_ ?_)) <;>
      dsimp [left, right, low, high] at hb <;> linarith [hb.1, hb.2.1, hb.2.2.1, hb.2.2.2]
  apply le_antisymm _ hlow
  rcases hp with h | h | h | h | h
  · have hh := (min_le_right (p 0 - 2) _).trans
      ((min_le_right (2 * width m + 13 / 2 - p 0) _).trans (min_le_right (2 - p 1) (p 1 + 2)))
    change rectangleLevel m p ≤ p 1 + 2 at hh
    rw [h.1] at hh
    dsimp [low] at hh
    linarith
  · have hh : rectangleLevel m p ≤ p 0 - 2 := min_le_left _ _
    rw [h.1] at hh
    dsimp [left] at hh
    linarith
  · have hh := (min_le_right (p 0 - 2) _).trans
      ((min_le_right (2 * width m + 13 / 2 - p 0) _).trans (min_le_left (2 - p 1) (p 1 + 2)))
    change rectangleLevel m p ≤ 2 - p 1 at hh
    rw [h.1] at hh
    dsimp [high] at hh
    linarith
  · have hh := (min_le_right (p 0 - 2) _).trans
      (min_le_left (2 * width m + 13 / 2 - p 0) (min (2 - p 1) (p 1 + 2)))
    change rectangleLevel m p ≤ 2 * width m + 13 / 2 - p 0 at hh
    rw [h.1] at hh
    dsimp [right] at hh
    linarith
  · have hh := (min_le_right (p 0 - 2) _).trans
      ((min_le_right (2 * width m + 13 / 2 - p 0) _).trans (min_le_right (2 - p 1) (p 1 + 2)))
    change rectangleLevel m p ≤ p 1 + 2 at hh
    rw [h.1] at hh
    dsimp [low] at hh
    linarith

/-- The explicit five-leg connector, with normalized time and physical width. -/
def unroundedConnector (q : ℝ × ℝ) : P := run m hm (5 * q.1) q.2

/-- The SAME path transported by the original rounding homeomorphism. -/
def planarConnector (q : ℝ × ℝ) : P := cornerComposition m (unroundedConnector m hm q)

theorem unroundedConnector_continuous : Continuous (unroundedConnector m hm) := by
  have hL := lLeft_continuous m hm
  have hR := lRight_continuous m hm
  apply continuous_pi
  intro i
  fin_cases i <;> dsimp [unroundedConnector, run, ramp, left, right, low, high] <;> fun_prop

theorem planarConnector_continuous : Continuous (planarConnector m hm) :=
  (cornerComposition m).continuous.comp (unroundedConnector_continuous m hm)

theorem planarConnector_mem (t y : ℝ) (ht : t ∈ Icc (0 : ℝ) 1)
    (hy : |y| ≤ slitHalfWidth m hm) : planarConnector m hm (t, y) ∈ outerPlanarCarrier m hm := by
  exact ⟨unroundedConnector m hm (t, y),
    fiveSides_mem m hm y hy _ (run_fiveSides m hm (5 * t) y
      ⟨by linarith [ht.1], by linarith [ht.2]⟩ hy), rfl⟩

theorem planarConnector_endpoints (y : ℝ) (hy : |y| ≤ slitHalfWidth m hm) :
    planarConnector m hm (0, y) = ![lLeft m hm (y - 2), y - 2] ∧
      planarConnector m hm (1, y) = ![lRight m hm (y - 2), y - 2] := by
  have hLR := (sub_pos.mp (l_width_pos m hm (y - 2))).le
  simp only [planarConnector, unroundedConnector, mul_zero, mul_one,
    run_zero, run_five, low]
  constructor
  · have h := cornerComposition_fixed_closed_slit m hm (lLeft m hm (y - 2)) (y - 2) ⟨le_rfl, hLR⟩
    exact h
  · have h := cornerComposition_fixed_closed_slit m hm (lRight m hm (y - 2)) (y - 2) ⟨hLR, le_rfl⟩
    exact h

/-- Exact three-dimensional binding to the original physical-one port axes. -/
theorem flat_planarConnector_endpoints (y : ℝ) (hy : |y| ≤ slitHalfWidth m hm) :
    flatLift (planarConnector m hm (0, y)) = originalZeroSlitStrip m hm (0, y) ∧
      flatLift (planarConnector m hm (1, y)) = originalZeroSlitStrip m hm (1, y) := by
  rw [(planarConnector_endpoints m hm y hy).1, (planarConnector_endpoints m hm y hy).2,
    originalZeroSlitStrip_formula m hm 0 y hy, originalZeroSlitStrip_formula m hm 1 y hy]
  simp [flatLift]

/-- The width parameter is recovered after undoing the actual corner map.
Consequently connectors at distinct widths have disjoint complete images. -/
theorem planarConnector_parameter_eq_of_eq (t s y z : ℝ)
    (ht : t ∈ Icc (0 : ℝ) 1) (hs : s ∈ Icc (0 : ℝ) 1)
    (hy : |y| ≤ slitHalfWidth m hm) (hz : |z| ≤ slitHalfWidth m hm)
    (he : planarConnector m hm (t, y) = planarConnector m hm (s, z)) : y = z := by
  have hrun := (cornerComposition m).injective he
  have hyLevel := rectangleLevel_of_fiveSides m hm y hy _
    (run_fiveSides m hm (5 * t) y ⟨by linarith [ht.1], by linarith [ht.2]⟩ hy)
  have hzLevel := rectangleLevel_of_fiveSides m hm z hz _
    (run_fiveSides m hm (5 * s) z ⟨by linarith [hs.1], by linarith [hs.2]⟩ hz)
  exact hyLevel.symm.trans ((congrArg (rectangleLevel m) hrun).trans hzLevel)

/-- A continuous path family on the whole closed time interval, in the
original rounded planar carrier. -/
def planarConnectorPath (y : ℝ) (hy : |y| ≤ slitHalfWidth m hm) :
    Path (![lLeft m hm (y - 2), y - 2] : P) ![lRight m hm (y - 2), y - 2] where
  toFun t := planarConnector m hm ((t : ℝ), y)
  continuous_toFun := by
    have hi : Continuous (fun t : unitInterval => ((t : ℝ), y)) :=
      continuous_subtype_val.prodMk continuous_const
    have h := (planarConnector_continuous m hm).comp hi
    exact h
  source' := (planarConnector_endpoints m hm y hy).1
  target' := (planarConnector_endpoints m hm y hy).2

theorem planarConnectorPath_mem (y : ℝ) (hy : |y| ≤ slitHalfWidth m hm) (t : unitInterval) :
    planarConnectorPath m hm y hy t ∈ outerPlanarCarrier m hm :=
  planarConnector_mem m hm t y t.property hy

theorem planarConnectorPath_disjoint (y z : ℝ) (hy : |y| ≤ slitHalfWidth m hm)
    (hz : |z| ≤ slitHalfWidth m hm) (hyz : y ≠ z) :
    Disjoint (Set.range (planarConnectorPath m hm y hy)) (Set.range (planarConnectorPath m hm z hz)) := by
  apply Set.disjoint_left.mpr
  rintro p ⟨t, rfl⟩ ⟨s, he⟩
  exact hyz (planarConnector_parameter_eq_of_eq m hm t s y z t.property s.property hy hz he.symm)

/-- The explicit planar path lifted to the original negative Bowl. -/
def bowlConnector (q : ℝ × ℝ) : E3 := negativeBowlLift m hm (planarConnector m hm q)

theorem bowlConnector_continuous : Continuous (bowlConnector m hm) :=
  (negativeBowlLift_continuous m hm).comp (planarConnector_continuous m hm)

theorem bowlConnector_projection (q : ℝ × ℝ) :
    PlanarLift.projection (bowlConnector m hm q) = planarConnector m hm q :=
  projection_negativeBowlLift m hm _

theorem bowlConnector_mem (t y : ℝ) (ht : t ∈ Icc (0 : ℝ) 1)
    (hy : |y| ≤ slitHalfWidth m hm) : bowlConnector m hm (t, y) ∈ negativeBowlSet m hm :=
  negativeBowlLift_mem m hm _ (planarConnector_mem m hm t y ht hy)

private theorem projection_flatLift (p : P) : PlanarLift.projection (flatLift p) = p := by
  ext i
  fin_cases i <;> rfl

/-- Graph reconstruction at the actual zero-height attaching edges preserves
the original endpoints exactly. -/
theorem bowlConnector_endpoints (y : ℝ) (hy : |y| ≤ slitHalfWidth m hm) :
    bowlConnector m hm (0, y) = originalZeroSlitStrip m hm (0, y) ∧
      bowlConnector m hm (1, y) = originalZeroSlitStrip m hm (1, y) := by
  have hp0 := congrArg PlanarLift.projection (flat_planarConnector_endpoints m hm y hy).1
  have hp1 := congrArg PlanarLift.projection (flat_planarConnector_endpoints m hm y hy).2
  rw [projection_flatLift] at hp0 hp1
  have hb := originalZeroSlitStrip_endpoints_mem_negativeBowl m hm y hy
  constructor
  · unfold bowlConnector
    rw [hp0]
    exact negativeBowlLift_projection m hm _ hb.1
  · unfold bowlConnector
    rw [hp1]
    exact negativeBowlLift_projection m hm _ hb.2

theorem bowlConnector_port_endpoints (y : ℝ) (hy : |y| ≤ slitHalfWidth m hm) :
    bowlConnector m hm (0, y) = portGraph m hm (firstCapIndex (1 : Fin 2)) y ∧
      bowlConnector m hm (1, y) = portGraph m hm (lastCapIndex (1 : Fin 2)) y := by
  exact ⟨(bowlConnector_endpoints m hm y hy).1.trans (originalZeroSlitStrip_endpoints m hm y).1,
    (bowlConnector_endpoints m hm y hy).2.trans (originalZeroSlitStrip_endpoints m hm y).2⟩

/-- The verified vertical deformation ends at the same planar connector. -/
theorem verticalScale_zero_bowlConnector (q : ℝ × ℝ) :
    verticalScale 0 (bowlConnector m hm q) = flatLift (planarConnector m hm q) := by
  rw [verticalScale_zero, bowlConnector_projection]

theorem bowlConnector_parameter_eq_of_eq (t s y z : ℝ)
    (ht : t ∈ Icc (0 : ℝ) 1) (hs : s ∈ Icc (0 : ℝ) 1)
    (hy : |y| ≤ slitHalfWidth m hm) (hz : |z| ≤ slitHalfWidth m hm)
    (he : bowlConnector m hm (t, y) = bowlConnector m hm (s, z)) : y = z := by
  apply planarConnector_parameter_eq_of_eq m hm t s y z ht hs hy hz
  have h := congrArg PlanarLift.projection he
  simpa only [bowlConnector_projection] using h

/-- A continuous actual Bowl path on the whole closed time interval, with the
original physical-one first-to-last endpoint order. -/
def bowlConnectorPath (y : ℝ) (hy : |y| ≤ slitHalfWidth m hm) :
    Path (portGraph m hm (firstCapIndex (1 : Fin 2)) y)
      (portGraph m hm (lastCapIndex (1 : Fin 2)) y) where
  toFun t := bowlConnector m hm ((t : ℝ), y)
  continuous_toFun := by
    exact Continuous.comp (g := bowlConnector m hm) (f := fun t : unitInterval => ((t : ℝ), y))
      (bowlConnector_continuous m hm) (continuous_subtype_val.prodMk continuous_const)
  source' := (bowlConnector_port_endpoints m hm y hy).1
  target' := (bowlConnector_port_endpoints m hm y hy).2

theorem bowlConnectorPath_mem (y : ℝ) (hy : |y| ≤ slitHalfWidth m hm) (t : unitInterval) :
    bowlConnectorPath m hm y hy t ∈ negativeBowlSet m hm :=
  bowlConnector_mem m hm t y t.property hy

theorem bowlConnectorPath_disjoint (y z : ℝ) (hy : |y| ≤ slitHalfWidth m hm)
    (hz : |z| ≤ slitHalfWidth m hm) (hyz : y ≠ z) :
    Disjoint (Set.range (bowlConnectorPath m hm y hy)) (Set.range (bowlConnectorPath m hm z hz)) := by
  apply Set.disjoint_left.mpr
  rintro p ⟨t, rfl⟩ ⟨s, he⟩
  exact hyz (bowlConnector_parameter_eq_of_eq m hm t s y z t.property s.property hy hz he.symm)

/-- Two distinct widths and their separated original Bowl paths are supplied
internally; no disjointness premise is taken as input. -/
theorem exists_two_separated_bowl_connectors :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ slitHalfWidth m hm ∧
      ∀ t s : unitInterval, bowlConnector m hm ((t : ℝ), -ε) ≠
        bowlConnector m hm ((s : ℝ), ε) := by
  let ε := slitHalfWidth m hm / 2
  have hε : 0 < ε := half_pos (slitHalfWidth_pos m hm)
  have hεw : ε ≤ slitHalfWidth m hm := by dsimp [ε]; linarith [slitHalfWidth_pos m hm]
  have hneg : |(-ε)| ≤ slitHalfWidth m hm := by simpa only [abs_neg, abs_of_pos hε] using hεw
  have hpos : |ε| ≤ slitHalfWidth m hm := by simpa only [abs_of_pos hε] using hεw
  refine ⟨ε, hε, hεw, ?_⟩
  intro t s he
  have h := bowlConnector_parameter_eq_of_eq m hm t s (-ε) ε t.property s.property hneg hpos he
  linarith

end KnotHolonomy.ProofExecution20261018.Task0302.PlanarBowlConnectors
