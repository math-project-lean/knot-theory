import Mathlib.Analysis.Distribution.Sobolev

noncomputable section
open MeasureTheory FourierTransform
open scoped SchwartzMap Laplacian FourierTransform LineDeriv BigOperators ENNReal
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.ProofExecution20261113.SpatialScalarSecondOrderLpControlsItsActualUniformValue

def ExpectedWholeB2405 : Prop :=
  let E := EuclideanSpace ℝ (Fin 3)
  let μ := (volume : Measure E)
  ∃ C : ℝ, 0 < C ∧
    (∀ (f : 𝓢(E, ℂ)) (x : E),
      ‖f x‖ ≤ C * (‖f.toLp 2 μ‖ + ‖(Δ f).toLp 2 μ‖)) ∧
    ∀ (f : 𝓢(E, ℝ)) (x : E),
      ‖f x‖ ≤ C * (‖f.toLp 2 μ‖ + ‖(Δ f).toLp 2 μ‖)


private abbrev E := EuclideanSpace ℝ (Fin 3)

private def weight (ξ : E) : ℝ := 1 + ‖ξ‖ ^ 2

private def invWeight (ξ : E) : ℝ := (weight ξ)⁻¹

private theorem weight_pos (ξ : E) : 0 < weight ξ := by
  unfold weight
  positivity

private theorem invWeight_nonneg (ξ : E) : 0 ≤ invWeight ξ :=
  inv_nonneg.mpr (weight_pos ξ).le

private theorem invWeight_memLp : MemLp invWeight 2 (volume : Measure E) := by
  have hd : (Module.finrank ℝ E : ℝ) < 4 := by norm_num [E]
  have hint := integrable_rpow_neg_one_add_norm_sq (E := E) (μ := volume) hd
  have hc : Continuous invWeight := by
    unfold invWeight
    exact (show Continuous weight by unfold weight; fun_prop).inv₀ (fun ξ => (weight_pos ξ).ne')
  refine (memLp_two_iff_integrable_sq hc.aestronglyMeasurable).2 ?_
  convert hint using 1
  funext ξ
  change ((weight ξ)⁻¹) ^ (2 : ℕ) = (weight ξ) ^ (-(4 : ℝ) / 2)
  rw [show (-(4 : ℝ) / 2) = -2 by norm_num,
    Real.rpow_neg (weight_pos ξ).le, Real.rpow_two, inv_pow]

private def invWeightIntegral : ℝ := ∫ ξ : E, invWeight ξ ^ 2 ∂volume

private def normalization : ℝ := ((2 * Real.pi) ^ 2)⁻¹

/-- The actual value minus the Fourier-normalized Laplacian. -/
private def adjusted (f : 𝓢(E, ℂ)) : 𝓢(E, ℂ) := f - normalization • Δ f

private theorem fourier_laplacian (f : 𝓢(E, ℂ)) (ξ : E) :
    𝓕 (Δ f) ξ = -((2 * Real.pi) ^ 2) • ((‖ξ‖ ^ 2 : ℝ) • 𝓕 f ξ) := by
  have hg : (fun ξ : E => ‖ξ‖ ^ 2).HasTemperateGrowth := by fun_prop
  rw [SchwartzMap.laplacian_eq_fourierMultiplierCLM, fourier_smul,
    SchwartzMap.fourierMultiplierCLM_apply, fourier_fourierInv_eq, smul_apply,
    SchwartzMap.smulLeftCLM_apply_apply hg]

private theorem fourier_adjusted (f : 𝓢(E, ℂ)) (ξ : E) :
    𝓕 (adjusted f) ξ = weight ξ • 𝓕 f ξ := by
  have hc : ((2 * Real.pi) ^ 2 : ℝ) ≠ 0 := by positivity
  have hsub : 𝓕 (adjusted f) = 𝓕 f - normalization • 𝓕 (Δ f) := by
    change fourierₗ ℝ 𝓢(E, ℂ) (f - normalization • Δ f) =
      fourierₗ ℝ 𝓢(E, ℂ) f - normalization • fourierₗ ℝ 𝓢(E, ℂ) (Δ f)
    rw [map_sub, map_smul]
  rw [hsub]
  change 𝓕 f ξ - normalization • 𝓕 (Δ f) ξ = weight ξ • 𝓕 f ξ
  rw [fourier_laplacian, smul_smul, normalization, mul_neg, inv_mul_cancel₀ hc, neg_one_smul,
    sub_neg_eq_add, weight, add_smul, one_smul]

private theorem fourier_inverse_bound (f : 𝓢(E, ℂ)) (x : E) :
    ‖f x‖ ≤ ∫ ξ : E, ‖𝓕 f ξ‖ ∂volume := by
  have hhat : Integrable (𝓕 (f : E → ℂ)) volume := by
    rw [← SchwartzMap.fourier_coe]
    exact (𝓕 f).integrable
  have h := congrFun (f.continuous.fourierInv_fourier_eq f.integrable hhat) x
  rw [← h, Real.fourierInv_eq]
  refine (norm_integral_le_integral_norm _).trans ?_
  simp only [Circle.norm_smul, SchwartzMap.fourier_coe, le_refl]

private theorem weighted_fourier_bound (f : 𝓢(E, ℂ)) :
    (∫ ξ : E, ‖𝓕 f ξ‖ ∂volume) ≤
      Real.sqrt invWeightIntegral * ‖(adjusted f).toLp 2 volume‖ := by
  let b : E → ℝ := fun ξ => ‖𝓕 (adjusted f) ξ‖
  have hb : MemLp b 2 (volume : Measure E) := ((𝓕 (adjusted f)).memLp 2 volume).norm
  have hb0 (ξ : E) : 0 ≤ b ξ := norm_nonneg _
  have hprod (ξ : E) : invWeight ξ * b ξ = ‖𝓕 f ξ‖ := by
    dsimp only [b]
    rw [fourier_adjusted, norm_smul, Real.norm_of_nonneg (weight_pos ξ).le, ← mul_assoc,
      invWeight, inv_mul_cancel₀ (weight_pos ξ).ne', one_mul]
  have hpq : (2 : ℝ).HolderConjugate 2 := by
    rw [Real.holderConjugate_iff]
    norm_num
  have hhold := integral_mul_le_Lp_mul_Lq_of_nonneg
    (μ := (volume : Measure E)) hpq (Filter.Eventually.of_forall invWeight_nonneg)
    (Filter.Eventually.of_forall hb0) (by simpa using invWeight_memLp) (by simpa using hb)
  have hbNorm : Real.sqrt (∫ ξ : E, b ξ ^ 2 ∂volume) = ‖(adjusted f).toLp 2 volume‖ := by
    rw [← SchwartzMap.norm_fourier_toL2_eq (adjusted f),
      SchwartzMap.norm_toLp' (by norm_num) (by norm_num)]
    norm_num [b, Real.rpow_two, ← Real.sqrt_eq_rpow]
  simp only [Real.rpow_two, ← Real.sqrt_eq_rpow] at hhold
  rw [hbNorm] at hhold
  simpa only [hprod, invWeightIntegral] using hhold

private theorem adjusted_norm_bound (f : 𝓢(E, ℂ)) :
    ‖(adjusted f).toLp 2 volume‖ ≤ ‖f.toLp 2 volume‖ + normalization * ‖(Δ f).toLp 2 volume‖ := by
  let L := SchwartzMap.toLpCLM ℝ ℂ 2 (volume : Measure E)
  change ‖L (f - normalization • Δ f)‖ ≤ ‖L f‖ + normalization * ‖L (Δ f)‖
  rw [map_sub, map_smul]
  calc
    _ ≤ ‖L f‖ + ‖normalization • L (Δ f)‖ := norm_sub_le _ _
    _ = _ := by
      rw [norm_smul, Real.norm_of_nonneg (show 0 ≤ normalization by unfold normalization; positivity)]

private def boundConstant : ℝ := (Real.sqrt invWeightIntegral + 1) * max 1 normalization

private theorem boundConstant_pos : 0 < boundConstant := by
  unfold boundConstant
  exact mul_pos (by positivity) (zero_lt_one.trans_le (le_max_left _ _))

private theorem complex_bound (f : 𝓢(E, ℂ)) (x : E) :
    ‖f x‖ ≤ boundConstant * (‖f.toLp 2 volume‖ + ‖(Δ f).toLp 2 volume‖) := by
  let A := ‖f.toLp 2 (volume : Measure E)‖
  let B := ‖(Δ f).toLp 2 (volume : Measure E)‖
  let M := max 1 normalization
  have hA : A ≤ M * A := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right
      (le_max_left (1 : ℝ) normalization) (norm_nonneg (f.toLp 2 (volume : Measure E)))
  have hB : normalization * B ≤ M * B :=
    mul_le_mul_of_nonneg_right (le_max_right (1 : ℝ) normalization) (norm_nonneg _)
  have hbound : A + normalization * B ≤ M * (A + B) := by
    rw [mul_add]
    exact add_le_add hA hB
  calc
    ‖f x‖ ≤ Real.sqrt invWeightIntegral * ‖(adjusted f).toLp 2 volume‖ :=
      (fourier_inverse_bound f x).trans (weighted_fourier_bound f)
    _ ≤ Real.sqrt invWeightIntegral * (M * (A + B)) :=
      mul_le_mul_of_nonneg_left ((adjusted_norm_bound f).trans hbound) (Real.sqrt_nonneg _)
    _ ≤ boundConstant * (A + B) := by
      change Real.sqrt invWeightIntegral * (M * (A + B)) ≤
        (Real.sqrt invWeightIntegral + 1) * M * (A + B)
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
        (mul_nonneg (zero_le_one.trans (le_max_left _ _)) (add_nonneg (norm_nonneg _) (norm_nonneg _)))

private def asComplex : 𝓢(E, ℝ) →L[ℝ] 𝓢(E, ℂ) :=
  SchwartzMap.postcompCLM Complex.ofRealCLM

private theorem asComplex_apply (f : 𝓢(E, ℝ)) (x : E) : asComplex f x = (f x : ℂ) := rfl

private theorem asComplex_lineDeriv (f : 𝓢(E, ℝ)) (v : E) :
    ∂_{v} (asComplex f) = asComplex (∂_{v} f) := by
  apply SchwartzMap.ext
  intro x
  have hd : fderiv ℝ (asComplex f) x = Complex.ofRealCLM.comp (fderiv ℝ f x) :=
    (Complex.ofRealCLM.hasFDerivAt.comp x (f.hasFDerivAt x)).fderiv
  rw [asComplex_apply, SchwartzMap.lineDerivOp_apply_eq_fderiv,
    SchwartzMap.lineDerivOp_apply_eq_fderiv, hd, ContinuousLinearMap.comp_apply,
    Complex.ofRealCLM_apply]

private theorem asComplex_laplacian (f : 𝓢(E, ℝ)) : Δ (asComplex f) = asComplex (Δ f) := by
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  rw [SchwartzMap.laplacian_eq_sum b, SchwartzMap.laplacian_eq_sum b, map_sum]
  simp only [asComplex_lineDeriv]

private theorem asComplex_norm_toLp_two (f : 𝓢(E, ℝ)) :
    ‖(asComplex f).toLp 2 (volume : Measure E)‖ = ‖f.toLp 2 (volume : Measure E)‖ := by
  rw [SchwartzMap.norm_toLp' (by norm_num) (by norm_num),
    SchwartzMap.norm_toLp' (by norm_num) (by norm_num)]
  simp only [asComplex_apply, Complex.norm_real]

/-- A common uniform value estimate for actual complex and real spatial Schwartz functions. -/
theorem spatial_scalar_second_order_lp_controls_its_actual_uniform_value : ExpectedWholeB2405 := by
  refine ⟨boundConstant, boundConstant_pos, complex_bound, ?_⟩
  intro f x
  simpa only [asComplex_apply, Complex.norm_real, asComplex_laplacian, asComplex_norm_toLp_two] using
    complex_bound (asComplex f) x
end KnotHolonomy.ProofExecution20261113.SpatialScalarSecondOrderLpControlsItsActualUniformValue
