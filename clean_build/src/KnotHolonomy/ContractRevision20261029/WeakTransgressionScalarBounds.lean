import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Scalar estimates used with the original physical weak tensors. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
open MeasureTheory Filter
open scoped ENNReal

namespace KnotHolonomy.ContractRevision20261029.WeakTransgressionScalarBounds

variable {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E]

/-- Cubic integrability on an infinite-volume space follows from L2 and L4.
No finite-measure or boundedness assumption occurs. -/
theorem integrable_norm_cube_of_memLp_two_four {f : α → E}
    (h2 : MemLp f 2 μ) (h4 : MemLp f 4 μ) :
    Integrable (fun q => ‖f q‖ ^ 3) μ := by
  have h2i := h2.integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0)
  have h4i := h4.integrable_norm_pow (by norm_num : (4 : ℕ) ≠ 0)
  apply (h2i.add h4i).mono' (h2.aestronglyMeasurable.norm.pow 3)
  apply Filter.Eventually.of_forall
  intro q
  change ‖‖f q‖ ^ 3‖ ≤ ‖f q‖ ^ 2 + ‖f q‖ ^ 4
  rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _)]
  nlinarith [sq_nonneg (‖f q‖ ^ 2 - ‖f q‖)]

/-- Scalar squared-norm energy supplies scalar-norm L2 membership without
requiring vector-valued measurability of the chosen coefficient carrier. -/
theorem memLp_norm_two_of_integrable_sq_norm {f : α → E}
    (hi : Integrable (fun q => ‖f q‖ ^ 2) μ) :
    MemLp (fun q => ‖f q‖) 2 μ := by
  have hm : AEStronglyMeasurable (fun q => ‖f q‖) μ := by
    have h := Real.continuous_sqrt.comp_aestronglyMeasurable hi.aestronglyMeasurable
    simpa only [Function.comp_def, Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _)] using h
  exact (memLp_two_iff_integrable_sq hm).mpr hi

#print axioms integrable_norm_cube_of_memLp_two_four
#print axioms memLp_norm_two_of_integrable_sq_norm
end KnotHolonomy.ContractRevision20261029.WeakTransgressionScalarBounds
end
