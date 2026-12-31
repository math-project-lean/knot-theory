import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002OrdinaryNativeNormIntegration
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

noncomputable section
open Set Filter Function MeasureTheory
open scoped ENNReal BigOperators
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002OrdinaryMeasuredNormIntegration

/-- A finite list of actual L2 representatives has the expected scalar norm
majorant. This does not assert measurability of any new native tensor. -/
theorem same_finite_L2_reads_bound_their_scalar_norm_majorant
    {A V I : Type*} [MeasurableSpace A] [NormedAddCommGroup V] [Fintype I]
    (μ : Measure A) (F : I → Lp V 2 μ) :
    MemLp (fun z => ∑ i : I, ‖F i z‖) 2 μ ∧
      eLpNorm (fun z => ∑ i : I, ‖F i z‖) 2 μ ≤
        ENNReal.ofReal (∑ i : I, ‖F i‖) := by
  classical
  constructor
  · exact memLp_finsetSum Finset.univ (fun i _ => (Lp.memLp (F i)).norm)
  · have h := eLpNorm_sum_le (μ := μ) (p := (2 : ℝ≥0∞))
      (f := fun i : I => fun z => ‖F i z‖) (s := Finset.univ) (by norm_num)
    have he (i : I) : eLpNorm (fun z => ‖F i z‖) 2 μ = ENNReal.ofReal ‖F i‖ := by
      rw [eLpNorm_norm _ (Lp.aestronglyMeasurable (F i)), Lp.norm_def,
        ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top (F i))]
    have hfun : (∑ i : I, fun z => ‖F i z‖) = (fun z => ∑ i : I, ‖F i z‖) := by
      funext z
      simp only [Finset.sum_apply]
    rw [hfun] at h
    simpa only [he,
      ENNReal.ofReal_sum_of_nonneg (fun i _ => norm_nonneg (F i))] using h

/-- The unchanged physical pushforward measure transfers a supported native
norm estimate to the same flat physical window. Only the already admitted
native read is assumed measurable; the coordinate density needs no additional
global measurability premise. -/
theorem same_measured_physical_window_integrates_its_supported_native_norm
    {P A V : Type*} [MeasurableSpace P] [MeasurableSpace A]
    [NormedAddCommGroup V]
    (μ : Measure P) (flat : Measure A) (ρ : A → ℝ≥0∞)
    (Ω : Set P) (hΩ : MeasurableSet Ω)
    (qMap : A → P) (hq : AEMeasurable qMap (flat.withDensity ρ))
    (hMeasured : Measure.map qMap (flat.withDensity ρ) = μ.restrict Ω)
    (upper : ℝ≥0∞) (hUpper : ∀ᵐ z ∂flat, ρ z ≤ upper)
    (N : P → V) (hN : AEStronglyMeasurable N μ)
    (hSupport : Function.support N ⊆ Ω)
    (f : A → ℝ) (C : ℝ)
    (hPoint : ∀ᵐ z ∂flat, ‖N (qMap z)‖ ≤ C * ‖f z‖) :
    eLpNorm N 2 μ ≤
      (ENNReal.ofReal C * upper ^ (1 / (2 : ℝ≥0∞)).toReal) * eLpNorm f 2 flat := by
  have hRestrict : eLpNorm N 2 μ = eLpNorm N 2 (μ.restrict Ω) := by
    rw [← eLpNorm_indicator_eq_eLpNorm_restrict hΩ, Set.indicator_eq_self.mpr hSupport]
  have hNmap : AEStronglyMeasurable N (Measure.map qMap (flat.withDensity ρ)) := by
    rw [hMeasured]
    exact hN.mono_measure Measure.restrict_le_self
  have hNcomp : AEStronglyMeasurable (N ∘ qMap) (flat.withDensity ρ) :=
    hNmap.comp_aemeasurable hq
  have hDensity : flat.withDensity ρ ≤ upper • flat := by
    simpa only [withDensity_const] using withDensity_mono hUpper
  have hPointPhys : ∀ᵐ z ∂flat.withDensity ρ,
      ‖(N ∘ qMap) z‖ ≤ C * ‖f z‖ :=
    (withDensity_absolutelyContinuous flat ρ).ae_le hPoint
  calc
    eLpNorm N 2 μ = eLpNorm N 2 (μ.restrict Ω) := hRestrict
    _ = eLpNorm (N ∘ qMap) 2 (flat.withDensity ρ) := by
      rw [← hMeasured, eLpNorm_map_measure hNmap hq]
    _ ≤ ENNReal.ofReal C * eLpNorm f 2 (flat.withDensity ρ) :=
      eLpNorm_le_mul_eLpNorm_of_ae_le_mul hNcomp hPointPhys 2
    _ ≤ ENNReal.ofReal C * (upper ^ (1 / (2 : ℝ≥0∞)).toReal * eLpNorm f 2 flat) :=
      mul_le_mul_right (eLpNorm_le_of_measure_le_smul hDensity) _
    _ = _ := (mul_assoc _ _ _).symm

/-- For the same actual physical L2 slots the preceding estimate has a finite
sum of their norms on the right, with the original density and pushforward
unchanged. This is applicable to the zero-plus-four first ordinary reads. -/
theorem same_measured_physical_L2_reads_bound_the_supported_native_norm
    {P A V W I : Type*} [MeasurableSpace P] [MeasurableSpace A]
    [NormedAddCommGroup V] [NormedAddCommGroup W] [Fintype I]
    (μ : Measure P) (flat : Measure A) (ρ : A → ℝ≥0∞)
    (Ω : Set P) (hΩ : MeasurableSet Ω)
    (qMap : A → P) (hq : AEMeasurable qMap (flat.withDensity ρ))
    (hMeasured : Measure.map qMap (flat.withDensity ρ) = μ.restrict Ω)
    (upper : ℝ≥0∞) (hUpper : ∀ᵐ z ∂flat, ρ z ≤ upper)
    (N : P → V) (hN : AEStronglyMeasurable N μ)
    (hSupport : Function.support N ⊆ Ω)
    (F : I → Lp W 2 flat) (C : ℝ)
    (hPoint : ∀ᵐ z ∂flat, ‖N (qMap z)‖ ≤ C * ∑ i : I, ‖F i z‖) :
    eLpNorm N 2 μ ≤
      (ENNReal.ofReal C * upper ^ (1 / (2 : ℝ≥0∞)).toReal) *
        ENNReal.ofReal (∑ i : I, ‖F i‖) := by
  have hMajor := (same_finite_L2_reads_bound_their_scalar_norm_majorant flat F).2
  have hPoint' : ∀ᵐ z ∂flat,
      ‖N (qMap z)‖ ≤ C * ‖∑ i : I, ‖F i z‖‖ := by
    filter_upwards [hPoint] with z hz
    simpa only [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg (fun i _ => norm_nonneg (F i z)))] using hz
  exact (same_measured_physical_window_integrates_its_supported_native_norm
    μ flat ρ Ω hΩ qMap hq hMeasured upper hUpper N hN hSupport
      (fun z => ∑ i : I, ‖F i z‖) C hPoint').trans (mul_le_mul_right hMajor _)

end KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002OrdinaryMeasuredNormIntegration
