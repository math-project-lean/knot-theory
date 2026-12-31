import KnotHolonomy.ConcretePhase
import KnotHolonomy.DiagonalLongitudeAlgebra
import KnotHolonomy.LongitudeFormula

/-!
# The concrete phase is the phase of the displayed longitude expression
The same diagonal parameter is used in the Riley root and in the Chebyshev
longitude ratio.  This proves the complex exponential identity including the
birth endpoint; the denominator is explicitly nonzero throughout the interval.
-/
namespace KnotHolonomy
open Set

noncomputable def diagonalMeridian (t : ℝ) : ℂ :=
  (Real.cos t : ℂ) + Complex.I * (Real.sin t : ℂ)

noncomputable def diagonalLongitudeRatio (m : ℕ) (u t : ℝ) : ℂ :=
  (-(diagonalMeridian t)⁻¹ * (diagonalA m u : ℂ) +
      diagonalMeridian t * (diagonalB m u : ℂ)) /
    (diagonalMeridian t * (diagonalA m u : ℂ) -
      (diagonalMeridian t)⁻¹ * (diagonalB m u : ℂ))

lemma diagonalMeridian_inv (t : ℝ) :
    (diagonalMeridian t)⁻¹ = (Real.cos t : ℂ) - Complex.I * (Real.sin t : ℂ) := by
  apply inv_eq_of_mul_eq_one_right
  apply Complex.ext <;>
    simp only [diagonalMeridian, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im, zero_mul, mul_zero, one_mul, mul_one, zero_add, add_zero, sub_zero, zero_sub, neg_zero] <;>
    nlinarith [Real.sin_sq_add_cos_sq t]

/-- The denominator in the printed longitude formula is nonzero, and its ratio
is precisely the exponential of the birth-normalized concrete phase. -/
theorem concreteLongitude_formula (m : ℕ) (hm : 2 ≤ m) (t : ℝ)
    (ht : t ∈ Icc (2 * Real.pi * birthFrequency (m : ℝ)) (3 / (5 * (m : ℝ)))) :
    (diagonalMeridian t * (diagonalA m ((concretePhaseModel m hm).u t) : ℂ) -
      (diagonalMeridian t)⁻¹ * (diagonalB m ((concretePhaseModel m hm).u t) : ℂ)) ≠ 0 ∧
    diagonalLongitudeRatio m ((concretePhaseModel m hm).u t) t =
      Complex.exp ((((concretePhaseModel m hm).beta t : ℝ) : ℂ) * Complex.I) := by
  let u : ℝ := diagonalParameter m hm t
  let a : ℝ := 2 * Real.tan (u / (2 * (m : ℝ))) * Real.sin u * Real.cos t
  let b : ℝ := 2 * Real.cos u * Real.sin t
  have hu : u ∈ Icc (0 : ℝ) 1 := diagonalParameter_mem m hm t
  have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hb : 0 < b := smallLongitudeDenominator_pos hm2 (u := fun _ => u) ht hu
  have hsub := diagonalA_sub_B_eq_tan m hm u hu
  have hadd := diagonalA_add_B m hm u
  have hD : diagonalMeridian t * (diagonalA m u : ℂ) -
      (diagonalMeridian t)⁻¹ * (diagonalB m u : ℂ) =
      -(a : ℂ) + Complex.I * (b : ℂ) := by
    rw [diagonalMeridian_inv]
    have hre : Real.cos t * (diagonalA m u - diagonalB m u) = -a := by
      rw [hsub]
      dsimp [a]
      ring
    have him : Real.sin t * (diagonalA m u + diagonalB m u) = b := by
      rw [hadd]
      dsimp [b]
      ring
    apply Complex.ext <;> simp only [diagonalMeridian, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im, zero_mul, mul_zero, one_mul, mul_one, zero_add, add_zero, sub_zero, zero_sub, neg_zero]
    · nlinarith only [hre]
    · nlinarith only [him]
  have hN : (diagonalMeridian t)⁻¹ * (diagonalA m u : ℂ) -
      diagonalMeridian t * (diagonalB m u : ℂ) =
      (starRingEnd ℂ) (diagonalMeridian t * (diagonalA m u : ℂ) -
        (diagonalMeridian t)⁻¹ * (diagonalB m u : ℂ)) := by
    rw [diagonalMeridian_inv]
    apply Complex.ext <;> simp [diagonalMeridian, Complex.mul_re, Complex.mul_im] <;> ring
  have hr : a / b = Real.tan (u / (2 * (m : ℝ))) * Real.tan u *
      Real.cos t / Real.sin t := by
    have hp := smallPhase_parameter_bounds hm2 hu
    have ha := smallPhase_angle_bounds hm2 ht
    have hcu : 0 < Real.cos u :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [hu.1, Real.pi_pos], hp.1⟩
    have hst : 0 < Real.sin t := Real.sin_pos_of_pos_of_lt_pi ha.1 (by linarith [Real.pi_pos])
    have htan : Real.tan u = Real.sin u / Real.cos u := Real.tan_eq_sin_div_cos u
    rw [htan]
    dsimp [a, b]
    field_simp
  constructor
  · change diagonalMeridian t * (diagonalA m u : ℂ) -
      (diagonalMeridian t)⁻¹ * (diagonalB m u : ℂ) ≠ 0
    rw [hD]
    exact longitude_denominator_ne_zero a b hb
  · change diagonalLongitudeRatio m u t =
      Complex.exp (((smallLongitudePhase (m : ℝ) (diagonalParameter m hm) t : ℝ) : ℂ) * Complex.I)
    unfold diagonalLongitudeRatio
    have hn : -(diagonalMeridian t)⁻¹ * (diagonalA m u : ℂ) +
        diagonalMeridian t * (diagonalB m u : ℂ) =
        -(starRingEnd ℂ) (-(a : ℂ) + Complex.I * (b : ℂ)) := by
      rw [← hD, ← hN]
      ring
    rw [hn, hD, neg_conj_div_eq_exp_arctan a b hb, hr]
    rfl

theorem concreteLongitude_eq_exp_phase (m : ℕ) (hm : 2 ≤ m) (t : ℝ)
    (ht : t ∈ Icc (2 * Real.pi * birthFrequency (m : ℝ)) (3 / (5 * (m : ℝ)))) :
    diagonalLongitudeRatio m ((concretePhaseModel m hm).u t) t =
      Complex.exp ((((concretePhaseModel m hm).beta t : ℝ) : ℂ) * Complex.I) :=
  (concreteLongitude_formula m hm t ht).2

end KnotHolonomy

