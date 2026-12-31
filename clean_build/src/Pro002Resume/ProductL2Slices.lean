import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.L2Space

noncomputable section
open MeasureTheory Filter
open scoped ENNReal
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false

namespace Pro002Resume.ProductL2Slices

/-- Literal product L2 coefficients have boundary L2 slices almost everywhere,
and the squared boundary norms are integrable in the original time measure.
This is a Fubini statement, without a preferred-frame or inverse admission claim. -/
theorem literal_product_L2_has_boundary_slices
    {B T E : Type*} [MeasurableSpace B] [MeasurableSpace T]
    [NormedAddCommGroup E] {μ : Measure B} {τ : Measure T}
    [SFinite μ] [SFinite τ] {f : B × T → E} (hf : MemLp f 2 (μ.prod τ)) :
    (∀ᵐ t ∂τ, MemLp (fun b => f (b,t)) 2 μ) ∧
    Integrable (fun t => ∫ b, ‖f (b,t)‖ ^ 2 ∂μ) τ ∧
    (∫ z, ‖f z‖ ^ 2 ∂μ.prod τ) = ∫ t, ∫ b, ‖f (b,t)‖ ^ 2 ∂μ ∂τ := by
  have hs : Integrable (fun z => ‖f z‖ ^ 2) (μ.prod τ) := hf.norm.integrable_sq
  refine ⟨?_, ?_, integral_prod_symm _ hs⟩
  · filter_upwards [hf.aestronglyMeasurable.prodMk_right, hs.prod_left_ae] with t htm hti
    exact (memLp_two_iff_integrable_sq_norm htm).mpr hti
  · exact hs.integral_prod_right

end Pro002Resume.ProductL2Slices
