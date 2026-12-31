import KnotHolonomy.RileyAlgebra
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp

/-!
# Quantitative endpoint bounds for the diagonal phase

The phase variable lies in `[0, 1]`. These estimates concern the displayed
Chebyshev and trigonometric expressions; no representation-theoretic or
holonomy identification is asserted here.
-/

namespace KnotHolonomy

/-- The squared sine coordinate in the diagonal Riley equation. -/
noncomputable def diagonalQ (m : ℕ) (u : ℝ) : ℝ :=
  Real.sin (u / (2 * (m : ℝ))) ^ 2 +
    1 / (4 * chebyshevS ((m : ℤ) - 1) (2 * Real.cos (u / (m : ℝ))) ^ 2)

@[simp] theorem diagonalQ_zero (m : ℕ) :
    diagonalQ m 0 = 1 / (4 * (m : ℝ) ^ 2) := by
  simp [diagonalQ, chebyshevS_at_two]

/-- The Chebyshev sine identity on the rescaled phase, including phase zero. -/
theorem chebyshevS_unit_phase_sin (m : ℕ) (hm : 2 ≤ m) (u : ℝ) :
    chebyshevS ((m : ℤ) - 1) (2 * Real.cos (u / (m : ℝ))) *
      Real.sin (u / (m : ℝ)) = Real.sin u := by
  have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
  simp [chebyshevS, Int.cast_sub, mul_div_cancel₀, hm0]

/-- The normalized Chebyshev denominator stays strictly positive on the phase interval. -/
theorem chebyshevS_pos_unit_phase (m : ℕ) (hm : 2 ≤ m) (u : ℝ)
    (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    0 < chebyshevS ((m : ℤ) - 1) (2 * Real.cos (u / (m : ℝ))) := by
  have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hmpos : (0 : ℝ) < m := by linarith
  rcases eq_or_lt_of_le hu.1 with rfl | hu0
  · simpa [chebyshevS_at_two] using hmpos
  have hupi : u < Real.pi := lt_of_le_of_lt hu.2 (by linarith [Real.one_le_pi_div_two])
  have hdivpos : 0 < u / (m : ℝ) := div_pos hu0 hmpos
  have hdivle : u / (m : ℝ) ≤ u := div_le_self hu.1 (by linarith)
  have hsin : 0 < Real.sin (u / (m : ℝ)) :=
    Real.sin_pos_of_pos_of_lt_pi hdivpos (lt_of_le_of_lt hdivle hupi)
  have hprod := chebyshevS_unit_phase_sin m hm u
  have hsin_u := Real.sin_pos_of_pos_of_lt_pi hu0 hupi
  nlinarith

/-- The same denominator is bounded above by its value at phase zero. -/
theorem chebyshevS_le_nat_unit_phase (m : ℕ) (hm : 2 ≤ m) (u : ℝ)
    (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    chebyshevS ((m : ℤ) - 1) (2 * Real.cos (u / (m : ℝ))) ≤ (m : ℝ) := by
  have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hmpos : (0 : ℝ) < m := by linarith
  have hm0 := ne_of_gt hmpos
  rcases eq_or_lt_of_le hu.1 with rfl | hu0
  · simp [chebyshevS_at_two]
  have hupi : u < Real.pi := lt_of_le_of_lt hu.2 (by linarith [Real.one_le_pi_div_two])
  have hdivpos : 0 < u / (m : ℝ) := div_pos hu0 hmpos
  have hdivle : u / (m : ℝ) ≤ u := div_le_self hu.1 (by linarith)
  have hsin : 0 < Real.sin (u / (m : ℝ)) :=
    Real.sin_pos_of_pos_of_lt_pi hdivpos (lt_of_le_of_lt hdivle hupi)
  have hsin_u := Real.sin_pos_of_pos_of_lt_pi hu0 hupi
  have hsum := Real.abs_sin_sum_le (Finset.range m) (fun _ => u / (m : ℝ))
  have hbound : Real.sin u ≤ (m : ℝ) * Real.sin (u / (m : ℝ)) := by
    simpa [Finset.sum_const, nsmul_eq_mul, mul_div_cancel₀, hm0,
      abs_of_pos hsin, abs_of_pos hsin_u] using hsum
  have hprod := chebyshevS_unit_phase_sin m hm u
  nlinarith

/-- A deliberately coarse consequence of the cubic sine bound. -/
theorem three_quarters_mul_le_sin {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    (3 / 4 : ℝ) * x ≤ Real.sin x := by
  have hx2 : x ^ 2 ≤ 1 := by nlinarith
  have hx3 : x ^ 3 ≤ x := by nlinarith [mul_nonneg hx0 (sub_nonneg.mpr hx2)]
  nlinarith [Real.sin_ge_sub_cube hx0]

/-- The upper phase endpoint covers the desired `3 / (5m)` sine coordinate. -/
theorem three_fifths_sq_le_diagonalQ_one (m : ℕ) (hm : 2 ≤ m) :
    (3 / (5 * (m : ℝ))) ^ 2 ≤ diagonalQ m 1 := by
  have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hmpos : (0 : ℝ) < m := by linarith
  have hm0 := ne_of_gt hmpos
  have hx0 : (0 : ℝ) ≤ 1 / (2 * (m : ℝ)) := by positivity
  have hx1 : (1 : ℝ) / (2 * (m : ℝ)) ≤ 1 := by
    apply (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (m : ℝ))).2
    linarith
  have hsin : (3 : ℝ) / (8 * (m : ℝ)) ≤ Real.sin (1 / (2 * (m : ℝ))) := by
    convert three_quarters_mul_le_sin hx0 hx1 using 1; ring
  have hsin_sq := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ 3 / (8 * (m : ℝ))) hsin 2
  have hSpos := chebyshevS_pos_unit_phase m hm 1 (by constructor <;> norm_num)
  have hSle := chebyshevS_le_nat_unit_phase m hm 1 (by constructor <;> norm_num)
  have hSsq := pow_le_pow_left₀ hSpos.le hSle 2
  have hinv : 1 / (4 * (m : ℝ) ^ 2) ≤
      1 / (4 * chebyshevS ((m : ℤ) - 1) (2 * Real.cos (1 / (m : ℝ))) ^ 2) :=
    one_div_le_one_div_of_le (by positivity) (by nlinarith)
  have hnum : (3 / (5 * (m : ℝ))) ^ 2 ≤
      (3 / (8 * (m : ℝ))) ^ 2 + 1 / (4 * (m : ℝ) ^ 2) := by
    field_simp
    nlinarith [sq_nonneg (m : ℝ)]
  dsimp [diagonalQ]
  linarith

end KnotHolonomy

