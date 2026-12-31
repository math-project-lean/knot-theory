import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable

noncomputable section
open Set Function MeasureTheory ContinuousLinearMap
open scoped Topology
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192

namespace KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002CliffordRecovery

/-- A continuous bilinear reconstruction from two measurable fields makes
every bilinear product with the original direction measurable. The direction
and the symbol that produced the measured row are not assumed measurable. -/
theorem the_same_measurable_reconstruction_supplies_all_bilinear_products
    {P E H W Z : Type*} [MeasurableSpace P]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (μ : Measure P) (reconstruct : H →L[ℝ] W →L[ℝ] E)
    (ξ : P → E) (b : P → H) (y : P → W)
    (hb : AEStronglyMeasurable b μ) (hy : AEStronglyMeasurable y μ)
    (hRecover : ∀ᵐ p ∂μ, reconstruct (b p) (y p) = ‖b p‖ ^ 2 • ξ p)
    (T : E →L[ℝ] H →L[ℝ] Z) :
    AEStronglyMeasurable (fun p => T (ξ p) (b p)) μ := by
  let recovered : P → E := fun p => (‖b p‖ ^ 2)⁻¹ • reconstruct (b p) (y p)
  have hEval : Continuous (fun q : (W →L[ℝ] E) × W => q.1 q.2) :=
    continuous_fst.clm_apply continuous_snd
  have hRecovered : AEStronglyMeasurable recovered μ :=
    (hb.norm.pow 2).inv₀.smul
      (hEval.comp_aestronglyMeasurable
        ((reconstruct.continuous.comp_aestronglyMeasurable hb).prodMk hy))
  have hProduct : AEStronglyMeasurable (fun p => T (recovered p) (b p)) μ :=
    (show Continuous (fun q : (H →L[ℝ] Z) × H => q.1 q.2) from
      continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable
        ((T.continuous.comp_aestronglyMeasurable hRecovered).prodMk hb)
  apply hProduct.congr
  filter_upwards [hRecover] with p hp
  by_cases hZero : b p = 0
  · simp only [hZero, map_zero]
  · have hNorm : ‖b p‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hZero)
    have hRecoverPoint : recovered p = ξ p := by
      dsimp only [recovered]
      rw [hp, smul_smul, inv_mul_cancel₀ hNorm, one_smul]
    rw [hRecoverPoint]


end KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002CliffordRecovery
