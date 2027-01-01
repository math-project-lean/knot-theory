import KnotHolonomy.ContractRevision20261109.SourceCornerMeasureConsistency

/-! Finite mass of an actual compact set contained in an original full
corner chart. The density bound is supplied by continuity on the actual
compact coordinate image, with no boundary or axis deletion. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold Filter Topology Bundle MeasureTheory
open scoped Topology Manifold ContDiff ENNReal
namespace KnotHolonomy.ContractRevision20261109.SourceCornerCompactMeasure
open SourceChartMetricDensity SourceCornerChartMeasure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [MeasurableSpace E] [BorelSpace E]
variable {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [MeasurableSpace M] [BorelSpace M] [T2Space M]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable (μ : Measure E) [IsFiniteMeasureOnCompacts μ]

theorem cornerChartMeasure_compact_lt_top (b : Module.Basis ι ℝ E)
    (g : ∀ z : M,TangentSpace I z →L[ℝ] TangentSpace I z →L[ℝ] ℝ)
    (p : M) (hrho : ContinuousOn (chartMetricDensity I b g p) (chartAt H p).target)
    (K : Set M) (hK : IsCompact K) (hKU : K⊆(chartAt H p).source) :
    cornerChartMeasure I μ b g p K<(⊤ : ℝ≥0∞) := by
  let C : Set E := I '' ((chartAt H p) '' K)
  have hC : IsCompact C :=
    (hK.image_of_continuousOn ((chartAt H p).continuousOn.mono hKU)).image I.continuous
  have hCV : C⊆cornerChartTarget I p := by
    rintro w ⟨z,⟨a,ha,rfl⟩,rfl⟩
    exact ⟨(chartAt H p) a,(chartAt H p).map_source (hKU ha),rfl⟩
  have hcont : ContinuousOn (fun w => chartMetricDensity I b g p (I.symm w)) C := by
    apply hrho.comp I.continuous_symm.continuousOn
    intro w hw
    rcases hCV hw with ⟨z,hz,rfl⟩
    simpa only [ModelWithCorners.left_inv] using hz
  obtain ⟨A,hA⟩ := hC.exists_bound_of_continuousOn hcont
  have hKmeas := hK.isClosed.measurableSet
  have hCmeas := hC.isClosed.measurableSet
  have hread := cornerChartMeasure_lintegral I μ b g p hrho
    (K.indicator (fun _ => (1:ℝ≥0∞))) (measurable_const.indicator hKmeas)
  calc
    cornerChartMeasure I μ b g p K=
      ∫⁻ w in cornerChartTarget I p,
        cornerChartDensity I b g p w * K.indicator (fun _ => (1:ℝ≥0∞)) (cornerChartPoint I p w) ∂μ := by
          simpa only [lintegral_indicator hKmeas,lintegral_one,Measure.restrict_apply_univ] using hread
    _≤∫⁻ w in cornerChartTarget I p,C.indicator (fun _ => ENNReal.ofReal A) w ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (cornerChartTarget_measurable I p)] with w hw
      by_cases hz : cornerChartPoint I p w∈K
      · have hwC : w∈C := by
          refine ⟨(chartAt H p) (cornerChartPoint I p w),⟨cornerChartPoint I p w,hz,rfl⟩,?_⟩
          rcases hw with ⟨z,hz',rfl⟩
          simp only [cornerChartPoint,ModelWithCorners.left_inv,(chartAt H p).right_inv hz']
        simp only [indicator_of_mem hz,mul_one,indicator_of_mem hwC,cornerChartDensity]
        apply ENNReal.ofReal_le_ofReal
        exact (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using hA w hwC)
      · simp only [indicator_of_notMem hz,mul_zero]
        exact zero_le
    _≤∫⁻ w,C.indicator (fun _ => ENNReal.ofReal A) w ∂μ :=
      lintegral_mono' Measure.restrict_le_self (le_refl _)
    _=ENNReal.ofReal A * μ C := by
      rw [lintegral_indicator hCmeas]
      simp only [lintegral_const,Measure.restrict_apply_univ]
    _< (⊤ : ℝ≥0∞) := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hC.measure_lt_top

#print axioms cornerChartMeasure_compact_lt_top
end KnotHolonomy.ContractRevision20261109.SourceCornerCompactMeasure
