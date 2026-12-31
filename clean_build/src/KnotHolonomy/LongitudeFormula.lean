import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-!
# The arctangent formula for a longitude eigenvalue

The identities hold for every real ratio; no choice of an argument branch is
assumed.  The final bridge uses the positive imaginary part of the denominator.
-/

namespace KnotHolonomy

lemma one_add_I_mul_ne_zero (R : ℝ) :
    (1 + Complex.I * (R : ℂ)) ≠ 0 := by
  intro h
  have hreal := congrArg Complex.re h
  simp at hreal

/-- The Cayley quotient is the exponential of the explicit arctangent phase. -/
theorem exp_neg_two_arctan_eq_ratio (R : ℝ) :
    Complex.exp (((-2 * Real.arctan R : ℝ) : ℂ) * Complex.I) =
      (1 - Complex.I * (R : ℂ)) / (1 + Complex.I * (R : ℂ)) := by
  have hc : Real.cos (Real.arctan R) ≠ 0 := (Real.cos_arctan_pos R).ne'
  have hs : Real.sin (Real.arctan R) = R * Real.cos (Real.arctan R) := by
    have ht := Real.tan_arctan R
    rw [Real.tan_eq_sin_div_cos] at ht
    exact (div_eq_iff hc).mp ht
  have hsq := Real.sin_sq_add_cos_sq (Real.arctan R)
  rw [hs] at hsq
  apply (eq_div_iff (one_add_I_mul_ne_zero R)).2
  apply Complex.ext
  · simp only [Complex.mul_re, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im, Complex.add_re, Complex.add_im,
      Complex.sub_re, Complex.one_re, Complex.one_im, Complex.I_re,
      Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.mul_im, zero_mul, mul_zero, one_mul, zero_add, add_zero, sub_zero]
    rw [show -2 * Real.arctan R = -(2 * Real.arctan R) by ring,
      Real.cos_neg, Real.sin_neg, Real.cos_two_mul, Real.sin_two_mul, hs]
    nlinarith [hsq]
  · simp only [Complex.mul_im, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im, Complex.add_re, Complex.add_im,
      Complex.sub_im, Complex.one_re, Complex.one_im, Complex.I_re,
      Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.mul_re, zero_mul, mul_zero, one_mul, zero_add, add_zero, sub_zero]
    rw [show -2 * Real.arctan R = -(2 * Real.arctan R) by ring,
      Real.cos_neg, Real.sin_neg, Real.cos_two_mul, Real.sin_two_mul, hs]
    ring

/-- A denominator with positive imaginary part is nonzero. -/
theorem longitude_denominator_ne_zero (a b : ℝ) (hb : 0 < b) :
    (-(a : ℂ) + Complex.I * (b : ℂ)) ≠ 0 := by
  intro h
  have him := congrArg Complex.im h
  simp at him
  exact hb.ne' him

/-- The conjugation quotient has the arctangent phase of the real ratio `a / b`. -/
theorem neg_conj_div_eq_exp_arctan (a b : ℝ) (hb : 0 < b) :
    -(starRingEnd ℂ) (-(a : ℂ) + Complex.I * (b : ℂ)) /
      (-(a : ℂ) + Complex.I * (b : ℂ)) =
      Complex.exp (((-2 * Real.arctan (a / b) : ℝ) : ℂ) * Complex.I) := by
  rw [exp_neg_two_arctan_eq_ratio]
  apply (div_eq_div_iff (longitude_denominator_ne_zero a b hb)
    (one_add_I_mul_ne_zero (a / b))).2
  apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im] <;> field_simp [hb.ne'] <;> ring

end KnotHolonomy

