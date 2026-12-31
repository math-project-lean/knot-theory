import KnotHolonomy.DiagonalQBounds

/-!
# Chebyshev differences in the diagonal longitude formula

The two differences below are algebraic expressions at the common phase.
Their sum and difference reduce to elementary trigonometric expressions.
-/

namespace KnotHolonomy

/-- The forward Chebyshev difference at the diagonal phase. -/
noncomputable def diagonalA (m : ℕ) (u : ℝ) : ℝ :=
  chebyshevS (m : ℤ) (2 * Real.cos (u / (m : ℝ))) -
    chebyshevS ((m : ℤ) - 1) (2 * Real.cos (u / (m : ℝ)))

/-- The preceding Chebyshev difference at the diagonal phase. -/
noncomputable def diagonalB (m : ℕ) (u : ℝ) : ℝ :=
  chebyshevS ((m : ℤ) - 1) (2 * Real.cos (u / (m : ℝ))) -
    chebyshevS ((m : ℤ) - 2) (2 * Real.cos (u / (m : ℝ)))

/-- The recurrence gives the difference without any positivity assumptions. -/
theorem diagonalA_sub_B (m : ℕ) (u : ℝ) :
    diagonalA m u - diagonalB m u =
      (2 * Real.cos (u / (m : ℝ)) - 2) *
        chebyshevS ((m : ℤ) - 1) (2 * Real.cos (u / (m : ℝ))) := by
  have hrec := chebyshevS_add_two ((m : ℤ) - 2) (2 * Real.cos (u / (m : ℝ)))
  have hi : (m : ℤ) - 2 + 1 = (m : ℤ) - 1 := by omega
  simp only [sub_add_cancel, hi] at hrec
  dsimp [diagonalA, diagonalB]
  nlinarith only [hrec]

/-- The sum is twice the cosine of the unscaled phase, including phase zero. -/
theorem diagonalA_add_B (m : ℕ) (hm : 2 ≤ m) (u : ℝ) :
    diagonalA m u + diagonalB m u = 2 * Real.cos u := by
  have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
  have hrec := chebyshevS_add_two ((m : ℤ) - 2) (2 * Real.cos (u / (m : ℝ)))
  have hi : (m : ℤ) - 2 + 1 = (m : ℤ) - 1 := by omega
  simp only [sub_add_cancel, hi] at hrec
  have hC : 2 * Real.cos u =
      2 * chebyshevS (m : ℤ) (2 * Real.cos (u / (m : ℝ))) -
        (2 * Real.cos (u / (m : ℝ))) *
          chebyshevS ((m : ℤ) - 1) (2 * Real.cos (u / (m : ℝ))) := by
    have h := congrArg
      (fun p : Polynomial ℝ => p.eval (2 * Real.cos (u / (m : ℝ))))
      (Polynomial.Chebyshev.C_eq_S_sub_X_mul_S ℝ (m : ℤ))
    simpa only [chebyshevS, Polynomial.eval_sub, Polynomial.eval_mul,
      Polynomial.eval_ofNat, Polynomial.eval_X,
      Polynomial.Chebyshev.C_two_mul_real_cos, Int.cast_natCast,
      mul_div_cancel₀ u hm0] using h
  dsimp [diagonalA, diagonalB]
  nlinarith only [hrec, hC]
/-- On the unit phase interval the difference is a tangent half-angle expression. -/
theorem diagonalA_sub_B_eq_tan (m : ℕ) (hm : 2 ≤ m) (u : ℝ)
    (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    diagonalA m u - diagonalB m u =
      -2 * Real.tan (u / (2 * (m : ℝ))) * Real.sin u := by
  have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hmpos : (0 : ℝ) < m := by linarith
  have hx0 : (0 : ℝ) ≤ u / (2 * (m : ℝ)) := div_nonneg hu.1 (by positivity)
  have hx1 : u / (2 * (m : ℝ)) < 1 := by
    apply (div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * (m : ℝ))).2
    linarith [hu.2]
  have hxcos : 0 < Real.cos (u / (2 * (m : ℝ))) :=
    Real.cos_pos_of_mem_Ioo ⟨lt_of_lt_of_le (neg_neg_of_pos Real.pi_div_two_pos) hx0,
      lt_of_lt_of_le hx1 Real.one_le_pi_div_two⟩
  have hangle : 2 * (u / (2 * (m : ℝ))) = u / (m : ℝ) := by ring
  have hsin : Real.sin (u / (m : ℝ)) =
      2 * Real.sin (u / (2 * (m : ℝ))) * Real.cos (u / (2 * (m : ℝ))) := by
    simpa only [hangle] using Real.sin_two_mul (u / (2 * (m : ℝ)))
  have hcos : Real.cos (u / (m : ℝ)) =
      1 - 2 * Real.sin (u / (2 * (m : ℝ))) ^ 2 := by
    simpa only [hangle] using Real.cos_two_mul_eq_one_sub (u / (2 * (m : ℝ)))
  have hprod := chebyshevS_unit_phase_sin m hm u
  rw [diagonalA_sub_B, Real.tan_eq_sin_div_cos, ← hprod, hsin, hcos]
  field_simp
  ring

end KnotHolonomy

