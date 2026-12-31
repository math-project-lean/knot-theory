import KnotHolonomy.DiagonalQBounds

/-!
# From the diagonal phase coordinate to the Riley equation

These identities connect the inverse phase construction to the displayed
Riley polynomial. They do not identify representations or assert gauge theory.
-/

namespace KnotHolonomy

/-- Equality of the phase coordinate and `sin² t` implies the diagonal Riley relation. -/
theorem diagonalRiley_of_q (m : ℕ) (hm : 2 ≤ m) (u t : ℝ)
    (hu : u ∈ Set.Icc (0 : ℝ) 1) (hq : diagonalQ m u = Real.sin t ^ 2) :
    (2 * Real.cos (u / (m : ℝ)) + 2 - 4 * Real.cos t ^ 2) *
      chebyshevS ((m : ℤ) - 1) (2 * Real.cos (u / (m : ℝ))) ^ 2 = 1 := by
  have hSpos := chebyshevS_pos_unit_phase m hm u hu
  have hden : 4 * chebyshevS ((m : ℤ) - 1) (2 * Real.cos (u / (m : ℝ))) ^ 2 ≠ 0 :=
    ne_of_gt (by positivity)
  have hangle : 2 * (u / (2 * (m : ℝ))) = u / (m : ℝ) := by ring
  have hcos : Real.cos (u / (m : ℝ)) =
      1 - 2 * Real.sin (u / (2 * (m : ℝ))) ^ 2 := by
    simpa only [hangle] using Real.cos_two_mul_eq_one_sub (u / (2 * (m : ℝ)))
  have hcoeff : 2 * Real.cos (u / (m : ℝ)) + 2 - 4 * Real.cos t ^ 2 =
      4 * (Real.sin t ^ 2 - Real.sin (u / (2 * (m : ℝ))) ^ 2) := by
    nlinarith [Real.sin_sq_add_cos_sq t]
  have hdiff : Real.sin t ^ 2 - Real.sin (u / (2 * (m : ℝ))) ^ 2 =
      1 / (4 * chebyshevS ((m : ℤ) - 1) (2 * Real.cos (u / (m : ℝ))) ^ 2) := by
    dsimp [diagonalQ] at hq
    linarith
  have hmul := (eq_div_iff hden).mp hdiff
  rw [hcoeff]
  nlinarith only [hmul]

/-- A phase satisfying the diagonal coordinate equation gives a full Riley root. -/
theorem rileyF_eq_zero_of_q (m : ℕ) (hm : 2 ≤ m) (u t : ℝ)
    (hu : u ∈ Set.Icc (0 : ℝ) 1) (hq : diagonalQ m u = Real.sin t ^ 2) :
    rileyF (m : ℤ) (4 * Real.cos t ^ 2) (2 * Real.cos (u / (m : ℝ))) = 0 :=
  rileyF_eq_zero_of_diagonal (m : ℤ) (4 * Real.cos t ^ 2)
    (2 * Real.cos (u / (m : ℝ))) (diagonalRiley_of_q m hm u t hu hq)

/-- At positive phase, the Chebyshev form is the usual trigonometric diagonal equation. -/
theorem diagonal_trig_of_q (m : ℕ) (hm : 2 ≤ m) (u t : ℝ)
    (hu : u ∈ Set.Icc (0 : ℝ) 1) (hu0 : 0 < u)
    (hq : diagonalQ m u = Real.sin t ^ 2) :
    Real.sin t ^ 2 = Real.sin (u / (2 * (m : ℝ))) ^ 2 +
      Real.sin (u / (m : ℝ)) ^ 2 / (4 * Real.sin u ^ 2) := by
  have hSpos := chebyshevS_pos_unit_phase m hm u hu
  have hsinu : 0 < Real.sin u :=
    Real.sin_pos_of_pos_of_lt_pi hu0
      (lt_of_le_of_lt hu.2 (by linarith [Real.one_le_pi_div_two]))
  have hprod := chebyshevS_unit_phase_sin m hm u
  have hratio :
      1 / (4 * chebyshevS ((m : ℤ) - 1) (2 * Real.cos (u / (m : ℝ))) ^ 2) =
      Real.sin (u / (m : ℝ)) ^ 2 / (4 * Real.sin u ^ 2) := by
    apply (div_eq_div_iff (ne_of_gt (by positivity)) (ne_of_gt (by positivity))).2
    rw [← hprod]
    ring
  rw [← hq]
  exact congrArg (Real.sin (u / (2 * (m : ℝ))) ^ 2 + ·) hratio

end KnotHolonomy
