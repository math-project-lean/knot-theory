import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

open Set

namespace KnotHolonomy

lemma inverse_sqrt_quarter_bound {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 4) :
    1 / Real.sqrt (1 - x ^ 2) ≤ 1 + (8 / 15) * x ^ 2 := by
  have hx2 : x ^ 2 ≤ 1 / 16 := by nlinarith
  have hr : 0 < 1 - x ^ 2 := by nlinarith
  let s := Real.sqrt (1 - x ^ 2)
  have hs : 0 < s := Real.sqrt_pos.2 hr
  have hs2 : s ^ 2 = 1 - x ^ 2 := Real.sq_sqrt hr.le
  have hslow : 15 / 16 ≤ s := by
    apply Real.le_sqrt_of_sq_le
    nlinarith
  have hden : 15 / 8 ≤ s * (1 + s) := by nlinarith
  have hid : 1 / s = 1 + x ^ 2 / (s * (1 + s)) := by
    field_simp [ne_of_gt hs, ne_of_gt (show 0 < 1 + s by linarith)]
    nlinarith
  change 1 / s ≤ _
  rw [hid]
  have hdiv := div_le_div_of_nonneg_left (sq_nonneg x) (show (0 : ℝ) < 15 / 8 by norm_num) hden
  calc
    1 + x ^ 2 / (s * (1 + s)) ≤ 1 + x ^ 2 / (15 / 8) := by linarith
    _ = 1 + (8 / 15) * x ^ 2 := by ring

lemma arcsin_quarter_cubic_bound {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 4) :
    Real.arcsin x ≤ x + (8 / 45) * x ^ 3 := by
  let f : ℝ → ℝ := fun y => y + (8 / 45) * y ^ 3 - Real.arcsin y
  let f' : ℝ → ℝ := fun y => 1 + (8 / 15) * y ^ 2 - 1 / Real.sqrt (1 - y ^ 2)
  have hf : Continuous f :=
    (continuous_id.add (continuous_const.mul (continuous_id.pow 3))).sub Real.continuous_arcsin
  have hderiv (y : ℝ) (hy : y ∈ interior (Icc (0 : ℝ) (1 / 4))) :
      HasDerivWithinAt f (f' y) (interior (Icc (0 : ℝ) (1 / 4))) y := by
    rw [interior_Icc] at hy
    have ha := Real.hasDerivAt_arcsin (x := y) (by linarith [hy.1]) (by linarith [hy.2])
    have hp := (hasDerivAt_id y).add (((hasDerivAt_id y).pow 3).const_mul (8 / 45))
    convert (hp.sub ha).hasDerivWithinAt using 1
    · rfl
    · dsimp [f']
      ring
  have hmono : MonotoneOn f (Icc (0 : ℝ) (1 / 4)) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _) hf.continuousOn hderiv (by
      intro y hy
      rw [interior_Icc] at hy
      have hb := inverse_sqrt_quarter_bound hy.1.le hy.2.le
      dsimp [f']
      linarith)
  have h := hmono (by norm_num : (0 : ℝ) ∈ Icc 0 (1 / 4)) ⟨hx0, hx1⟩ hx0
  simpa [f, sub_nonneg] using h


/-- On the quarter interval, the cubic estimate implies a rational linear bound. -/
theorem arcsin_quarter_linear_bound {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 4) :
    Real.arcsin x ≤ (91 / 90) * x := by
  have hc := arcsin_quarter_cubic_bound hx0 hx1
  have hx2 : x ^ 2 ≤ 1 / 16 := by nlinarith
  have hp := mul_nonneg hx0 (show 0 ≤ 1 / 16 - x ^ 2 by linarith)
  nlinarith

/-- The concrete reducible birth frequency for a real parameter `m`. -/
noncomputable def birthFrequency (m : ℝ) : ℝ :=
  Real.arcsin (1 / (2 * m)) / (2 * Real.pi)

/-- Exact birth bounds; only the real parameter condition `2 ≤ m` is assumed. -/
theorem birthFrequency_bounds {m : ℝ} (hm : 2 ≤ m) :
    0 < birthFrequency m ∧
    1 / (4 * Real.pi) ≤ m * birthFrequency m ∧
    m * birthFrequency m ≤ 91 / (360 * Real.pi) := by
  have hm0 : 0 < m := by linarith
  let x : ℝ := 1 / (2 * m)
  have hx0 : 0 < x := by dsimp [x]; positivity
  have hx1 : x ≤ 1 / 4 := by
    dsimp [x]
    apply (div_le_iff₀ (show 0 < 2 * m by positivity)).2
    nlinarith
  have hmx : m * x = 1 / 2 := by dsimp [x]; field_simp
  have hlow : x ≤ Real.arcsin x := by
    have h := Real.sin_le (Real.arcsin_nonneg.mpr hx0.le)
    rwa [Real.sin_arcsin (by linarith : -1 ≤ x) (by linarith : x ≤ 1)] at h
  have hup := arcsin_quarter_linear_bound hx0.le hx1
  have hscaledlow : 1 / 2 ≤ m * Real.arcsin x := by
    have h := mul_le_mul_of_nonneg_left hlow hm0.le
    rwa [hmx] at h
  have hscaledup : m * Real.arcsin x ≤ 91 / 180 := by
    have h := mul_le_mul_of_nonneg_left hup hm0.le
    nlinarith [hmx]
  have hw : (m * birthFrequency m) * (2 * Real.pi) = m * Real.arcsin x := by
    dsimp [birthFrequency, x]
    field_simp
  refine ⟨?_, ?_, ?_⟩
  · exact div_pos (Real.arcsin_pos.mpr hx0) (by positivity)
  · apply (div_le_iff₀ (show 0 < 4 * Real.pi by positivity)).2
    nlinarith [hw]
  · apply (le_div_iff₀ (show 0 < 360 * Real.pi by positivity)).2
    nlinarith [hw]

/-- A convenient phase-window bound following from the sharper birth bound. -/
theorem birthFrequency_phase_bound {m : ℝ} (hm : 2 ≤ m) :
    2 * Real.pi * birthFrequency m ≤ 11 / (20 * m) := by
  have hm0 : 0 < m := by linarith
  have hb := (le_div_iff₀ (show 0 < 360 * Real.pi by positivity)).mp
    (birthFrequency_bounds hm).2.2
  apply (le_div_iff₀ (show 0 < 20 * m by positivity)).2
  nlinarith

end KnotHolonomy
