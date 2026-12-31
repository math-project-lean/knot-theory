import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002CliffordRecovery

noncomputable section
open Set Function MeasureTheory ContinuousLinearMap
open scoped Topology
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192

namespace KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002CliffordRecoveryOnSupport

/-- The same measured reconstruction also controls products with any already
measurable row that vanishes almost everywhere wherever the original source
row vanishes. This is a transfer statement, not an assertion that arbitrary
higher native jets already satisfy that zero-set condition. -/
theorem the_same_reconstruction_supplies_products_with_every_existing_row_on_its_support
    {P E H W V Z : Type*} [MeasurableSpace P]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (μ : Measure P) (reconstruct : H →L[ℝ] W →L[ℝ] E)
    (ξ : P → E) (b : P → H) (y : P → W) (v : P → V)
    (hb : AEStronglyMeasurable b μ) (hy : AEStronglyMeasurable y μ)
    (hv : AEStronglyMeasurable v μ)
    (hRecover : ∀ᵐ p ∂μ, reconstruct (b p) (y p) = ‖b p‖ ^ 2 • ξ p)
    (hZero : ∀ᵐ p ∂μ, b p = 0 → v p = 0)
    (T : E →L[ℝ] V →L[ℝ] Z) :
    AEStronglyMeasurable (fun p => T (ξ p) (v p)) μ := by
  let recovered : P → E := fun p => (‖b p‖ ^ 2)⁻¹ • reconstruct (b p) (y p)
  have hEval : Continuous (fun q : (W →L[ℝ] E) × W => q.1 q.2) :=
    continuous_fst.clm_apply continuous_snd
  have hRecovered : AEStronglyMeasurable recovered μ :=
    (hb.norm.pow 2).inv₀.smul
      (hEval.comp_aestronglyMeasurable
        ((reconstruct.continuous.comp_aestronglyMeasurable hb).prodMk hy))
  have hProduct : AEStronglyMeasurable (fun p => T (recovered p) (v p)) μ :=
    (show Continuous (fun q : (V →L[ℝ] Z) × V => q.1 q.2) from
      continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable
        ((T.continuous.comp_aestronglyMeasurable hRecovered).prodMk hv)
  apply hProduct.congr
  filter_upwards [hRecover, hZero] with p hp hz
  by_cases hbp : b p = 0
  · simp only [hz hbp, map_zero]
  · have hNorm : ‖b p‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hbp)
    have hRecoverPoint : recovered p = ξ p := by
      dsimp only [recovered]
      rw [hp, smul_smul, inv_mul_cancel₀ hNorm, one_smul]
    rw [hRecoverPoint]

end KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002CliffordRecoveryOnSupport
