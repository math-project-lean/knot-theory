import Pro002Resume.ProductL2Profile
import Mathlib.MeasureTheory.Integral.Prod

noncomputable section
open Set Function Filter MeasureTheory
open scoped ENNReal Topology InnerProductSpace
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 500000

namespace Pro002V004.OriginalFixedStripProductL2Norm

open Pro002Resume.ProductL2Profile

/-- A fixed time cutoff and an unchanged boundary coefficient have the
literal product L2 norm. The same representative and the same two measures
are retained, so this estimate applies directly to the native strip lift. -/
theorem the_same_separated_strip_coefficient_has_the_exact_product_norm
    {B T E : Type*} [MeasurableSpace B] [MeasurableSpace T]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {mu : Measure B} {tau : Measure T} [SFinite mu] [SFinite tau]
    {f : B → E} (hf : MemLp f 2 mu)
    {eta : T → ℝ} (hEta : MemLp eta 2 tau) :
    ∃ hProduct : MemLp (fun p : B × T => eta p.2 • f p.1) 2 (mu.prod tau),
      ‖hProduct.toLp (fun p : B × T => eta p.2 • f p.1)‖ =
        ‖hEta.toLp eta‖ * ‖hf.toLp f‖ := by
  have hMeas : AEStronglyMeasurable (fun p : B × T => eta p.2 • f p.1)
      (mu.prod tau) :=
    hEta.aestronglyMeasurable.comp_snd.smul hf.aestronglyMeasurable.comp_fst
  have hProduct : MemLp (fun p : B × T => eta p.2 • f p.1) 2 (mu.prod tau) := by
    apply (memLp_two_iff_integrable_sq_norm hMeas).mpr
    apply (hf.norm.integrable_sq.mul_prod hEta.norm.integrable_sq).congr
    exact Eventually.of_forall fun p => by
      simp only [norm_smul,mul_pow]
      ring
  refine ⟨hProduct,?_⟩
  have hSquare : ‖hProduct.toLp (fun p : B × T => eta p.2 • f p.1)‖ ^ 2 =
      (‖hEta.toLp eta‖ * ‖hf.toLp f‖) ^ 2 := by
    rw [toLp_norm_sq hProduct]
    calc
      (∫ p : B × T, ‖eta p.2 • f p.1‖ ^ 2 ∂mu.prod tau) =
          ∫ p : B × T, ‖f p.1‖ ^ 2 * ‖eta p.2‖ ^ 2 ∂mu.prod tau := by
        apply integral_congr_ae
        exact Eventually.of_forall fun p => by
          simp only [norm_smul,mul_pow]
          ring
      _ = (∫ b, ‖f b‖ ^ 2 ∂mu) * (∫ t, ‖eta t‖ ^ 2 ∂tau) :=
        integral_prod_mul (fun b => ‖f b‖ ^ 2) (fun t => ‖eta t‖ ^ 2)
      _ = (‖hEta.toLp eta‖ * ‖hf.toLp f‖) ^ 2 := by
        rw [← toLp_norm_sq hf,← toLp_norm_sq hEta]
        ring
  nlinarith [norm_nonneg (hProduct.toLp (fun p : B × T => eta p.2 • f p.1)),
    mul_nonneg (norm_nonneg (hEta.toLp eta)) (norm_nonneg (hf.toLp f))]

end Pro002V004.OriginalFixedStripProductL2Norm
