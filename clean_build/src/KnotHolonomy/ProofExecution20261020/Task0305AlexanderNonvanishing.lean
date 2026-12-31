import KnotHolonomy.ProofExecution20261020.Task0305AlexanderModelIdentification
import KnotHolonomy.ProofExecution20261020.Task0305AlexanderInterior

/-!
# Nonvanishing of the original actual-surface Alexander determinant

The exact actual determinant equals the original written polynomial. The
original interior calculation makes its real quotient factor strictly negative,
so a zero determinant would contradict that same quotient identity.
-/
noncomputable section
set_option autoImplicit false

namespace KnotHolonomy.ProofExecution20261020.Task0305AlexanderNonvanishing
open KnotHolonomy.ProofContracts20261013.Classical
open KnotHolonomy.Dots.Interface
open KnotHolonomy.ProofExecution20261020.Task0305AlexanderModelIdentification
open KnotHolonomy.ProofExecution20261020.Task0305AlexanderInterior

/-- Exact original third output, with the actual determinant and original
spectral domain. No sign, sine, model or pairing premise is added. -/
theorem actualSurfaceAlexanderNonvanishing_goal : ActualSurfaceAlexanderNonvanishingGoal := by
  intro m hm0 h2 x hx
  obtain ⟨hsin, hquotient⟩ := alexanderInteriorCalculation_goal m h2 x hx
  have hnegative : (1 - 4 * (m : ℝ)^2 * Real.sin (2 * Real.pi * (x : ℝ))^2 : ℝ) < 0 := by
    nlinarith [sq_nonneg (2 * (m : ℝ) * Real.sin (2 * Real.pi * (x : ℝ)) - 1)]
  intro hzero
  have hwritten : writtenAlexanderValue m (spectralUnit (x : ℝ)) = 0 :=
    (actualSurfaceAlexanderValue_eq_written m hm0 h2 (spectralUnit (x : ℝ))).symm.trans hzero
  have hcast : ((1 - 4 * (m : ℝ)^2 * Real.sin (2 * Real.pi * (x : ℝ))^2 : ℝ) : ℂ) = 0 := by
    calc
      _ = writtenAlexanderValue m (spectralUnit (x : ℝ)) / spectralUnit (x : ℝ) := hquotient.symm
      _ = 0 := by rw [hwritten, zero_div]
  have hreal : (1 - 4 * (m : ℝ)^2 * Real.sin (2 * Real.pi * (x : ℝ))^2 : ℝ) = 0 := by
    exact_mod_cast hcast
  exact (ne_of_lt hnegative) hreal

end KnotHolonomy.ProofExecution20261020.Task0305AlexanderNonvanishing