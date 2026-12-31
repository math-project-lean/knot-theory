import KnotHolonomy.ProofContracts20261013.ClassicalSpectral
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# The original strict Alexander interior calculation

The real inequality is derived from the original parameter domain. The complex
identity retains exactly the original factor-four spectral unit and literal
written polynomial. No sine or exponential identity is a final input premise.
-/
noncomputable section
set_option autoImplicit false

namespace KnotHolonomy.ProofExecution20261020.Task0305AlexanderInterior
open KnotHolonomy.ProofContracts20261013.Classical
open KnotHolonomy.Dots.Interface

/-- Algebraic normal form of the original written polynomial at a nonzero
complex argument. The actual spectral argument will be proved nonzero. -/
theorem writtenAlexanderValue_div_normalForm (m : ℕ) (z : ℂ) (hz : z ≠ 0) :
    writtenAlexanderValue m z / z =
      (m : ℂ)^2 * (z + z⁻¹) + (1 - 2 * (m : ℂ)^2) := by
  unfold writtenAlexanderValue
  field_simp [hz]
  ring

/-- The original spectral unit is nonzero for every real frequency. -/
theorem spectralUnit_ne_zero (omega : ℝ) : spectralUnit omega ≠ 0 :=
  Complex.exp_ne_zero _

/-- Exact half-angle calculation for the literal factor-four spectral unit. -/
theorem spectralUnit_add_inv (omega : ℝ) :
    spectralUnit omega + (spectralUnit omega)⁻¹ =
      ((2 - 4 * Real.sin (2 * Real.pi * omega)^2 : ℝ) : ℂ) := by
  have hsum0 (x : ℂ) :
      Complex.exp (x * Complex.I) + (Complex.exp (x * Complex.I))⁻¹ =
        2 * Complex.cos x := by
    rw [← Complex.exp_neg,
      (show -(x * Complex.I) = (-x) * Complex.I by ring),
      Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]
    ring
  unfold spectralUnit
  rw [hsum0, ← Complex.ofReal_cos]
  have ht : 4 * Real.pi * omega = 2 * (2 * Real.pi * omega) := by ring
  rw [ht, Real.cos_two_mul_eq_one_sub]
  push_cast
  ring

/-- The quotient identity of the original goal, proved for every real frequency. -/
theorem writtenAlexanderValue_spectral_quotient (m : ℕ) (omega : ℝ) :
    writtenAlexanderValue m (spectralUnit omega) / spectralUnit omega =
      ((1 - 4 * (m : ℝ)^2 * Real.sin (2 * Real.pi * omega)^2 : ℝ) : ℂ) := by
  rw [writtenAlexanderValue_div_normalForm m (spectralUnit omega) (spectralUnit_ne_zero omega),
    spectralUnit_add_inv omega]
  push_cast
  ring
/-- The strict sine inequality follows from the original birth-frequency
condition and the already proved original small-holonomy upper bound. -/
theorem strict_sine_of_spectral (m : ℕ) (hm : 2 ≤ m) (x : ParameterInterval m)
    (hx : x ∈ spectralParameters m) :
    1 < 2 * (m : ℝ) * Real.sin (2 * Real.pi * (x : ℝ)) := by
  have hmR : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < (m : ℝ) := by linarith
  have hd : (0 : ℝ) < 2 * (m : ℝ) := by positivity
  have hq0 : (0 : ℝ) ≤ 1 / (2 * (m : ℝ)) := by positivity
  have hqlo : (-1 : ℝ) ≤ 1 / (2 * (m : ℝ)) := by linarith
  have hq1 : (1 : ℝ) / (2 * (m : ℝ)) ≤ 1 := by
    apply (div_le_iff₀ hd).mpr
    linarith
  have hbirth : birthFrequency (m : ℝ) < (x : ℝ) := hx.1
  change Real.arcsin (1 / (2 * (m : ℝ))) / (2 * Real.pi) < (x : ℝ) at hbirth
  have harc_lt : Real.arcsin (1 / (2 * (m : ℝ))) < 2 * Real.pi * (x : ℝ) := by
    calc
      Real.arcsin (1 / (2 * (m : ℝ))) < (x : ℝ) * (2 * Real.pi) :=
        (div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * Real.pi)).mp hbirth
      _ = 2 * Real.pi * (x : ℝ) := mul_comm _ _
  have hquarter : (x : ℝ) < 1 / 4 := by
    have hp := small_holonomy_period_neg m hm x
    linarith
  have hangle_upper : 2 * Real.pi * (x : ℝ) ≤ Real.pi / 2 := by
    calc
      2 * Real.pi * (x : ℝ) ≤ 2 * Real.pi * (1 / 4) :=
        mul_le_mul_of_nonneg_left hquarter.le (by positivity)
      _ = Real.pi / 2 := by ring
  have hsin := Real.sin_lt_sin_of_lt_of_le_pi_div_two
    (Real.neg_pi_div_two_le_arcsin (1 / (2 * (m : ℝ)))) hangle_upper harc_lt
  rw [Real.sin_arcsin hqlo hq1] at hsin
  have hscaled := mul_lt_mul_of_pos_left hsin hd
  simpa only [one_div, mul_inv_cancel₀ hd.ne'] using hscaled

/-- Both exact original interior outputs, with all original domain binders. -/
theorem alexanderInteriorCalculation_goal : AlexanderInteriorCalculationGoal := by
  intro m hm x hx
  exact ⟨strict_sine_of_spectral m hm x hx,
    writtenAlexanderValue_spectral_quotient m (x : ℝ)⟩
end KnotHolonomy.ProofExecution20261020.Task0305AlexanderInterior