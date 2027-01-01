import KnotHolonomy.ContractRevision20261109.SourceCornerChartMeasure

/-! Actual local density measures coincide on their physical chart
intersection. This is derived from the same within-chart Jacobian law. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold Filter Topology Bundle MeasureTheory
open scoped Topology Manifold ContDiff ENNReal
namespace KnotHolonomy.ContractRevision20261109.SourceCornerMeasureConsistency
open SourceChartMetricDensity SourceCornerChartOverlap SourceCornerDensityChangeVariables
open SourceCornerChartMeasure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable [MeasurableSpace E] [BorelSpace E]
variable {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [MeasurableSpace M] [BorelSpace M]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable (μ : Measure E) [μ.IsAddHaarMeasure]

theorem cornerChartMeasure_restrict_lintegral (b : Module.Basis ι ℝ E)
    (g : ∀ z : M,TangentSpace I z →L[ℝ] TangentSpace I z →L[ℝ] ℝ)
    (p q : M) (hrho : ContinuousOn (chartMetricDensity I b g p) (chartAt H p).target)
    (f : M → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ z,f z ∂(cornerChartMeasure I μ b g p).restrict (chartAt H q).source)=
      ∫⁻ w in cornerChartDomain I p q,
        cornerChartDensity I b g p w * f (cornerChartPoint I p w) ∂μ := by
  have hq := (chartAt H q).open_source.measurableSet
  rw [←lintegral_indicator hq,
    cornerChartMeasure_lintegral I μ b g p hrho _ (hf.indicator hq)]
  calc
    _=∫⁻ w in cornerChartTarget I p,
        (cornerChartDomain I p q).indicator
          (fun w => cornerChartDensity I b g p w * f (cornerChartPoint I p w)) w ∂μ := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem (cornerChartTarget_measurable I p)] with w hw
      by_cases hz : cornerChartPoint I p w∈(chartAt H q).source
      · have hd : w∈cornerChartDomain I p q := by rw [cornerChartDomain_eq];exact ⟨hw,hz⟩
        simp only [indicator_of_mem hz,indicator_of_mem hd]
      · have hd : w∉cornerChartDomain I p q := by rw [cornerChartDomain_eq];exact fun h => hz h.2
        simp only [indicator_of_notMem hz,indicator_of_notMem hd,mul_zero]
    _=_ := by
      rw [lintegral_indicator (cornerChartDomain_measurable I p q),
        Measure.restrict_restrict (cornerChartDomain_measurable I p q)]
      have hs : cornerChartDomain I p q⊆cornerChartTarget I p := by
        rw [cornerChartDomain_eq];exact inter_subset_left
      rw [inter_eq_left.mpr hs]

theorem cornerChartMeasure_consistent (b : Module.Basis ι ℝ E)
    (g : ∀ z : M,TangentSpace I z →L[ℝ] TangentSpace I z →L[ℝ] ℝ)
    (p q : M)
    (hp : ContinuousOn (chartMetricDensity I b g p) (chartAt H p).target)
    (hq : ContinuousOn (chartMetricDensity I b g q) (chartAt H q).target) :
    (cornerChartMeasure I μ b g p).restrict (chartAt H q).source=
      (cornerChartMeasure I μ b g q).restrict (chartAt H p).source := by
  apply Measure.ext_of_lintegral
  intro f hf
  rw [cornerChartMeasure_restrict_lintegral I μ b g p q hp f hf,
    cornerChartMeasure_restrict_lintegral I μ b g q p hq f hf]
  exact (cornerChart_metric_density_lintegral I μ b g p q f).symm

#print axioms cornerChartMeasure_consistent
end KnotHolonomy.ContractRevision20261109.SourceCornerMeasureConsistency
