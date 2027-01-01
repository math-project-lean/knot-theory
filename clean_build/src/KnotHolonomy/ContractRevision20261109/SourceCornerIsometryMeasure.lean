import KnotHolonomy.ContractRevision20261109.SourceCornerIsometryDensity
import KnotHolonomy.ContractRevision20261109.SourceCornerChartMeasure

/-! Pushforward of the SAME local metric density under the actual smooth
isometry, on the full physical overlap. Global chart inverses are only
used under their original restricted measures. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold Filter Topology Bundle MeasureTheory
open scoped Topology Manifold ContDiff ENNReal
namespace KnotHolonomy.ContractRevision20261109.SourceCornerIsometryMeasure
open SourceChartMetricDensity SourceCornerChartMeasure
open SourceCornerIsometryCoordinates SourceCornerIsometryDensity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable [MeasurableSpace E] [BorelSpace E]
variable {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [MeasurableSpace M] [BorelSpace M]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable (μ : Measure E) [μ.IsAddHaarMeasure]

theorem cornerIsometryDomain_eq (f : M ≃ₜ M) (p q : M) :
    cornerIsometryDomain I f p q=cornerChartTarget I p ∩
      (cornerChartPoint I p) ⁻¹' (f ⁻¹' (chartAt H q).source) := by
  ext w
  constructor
  · rintro ⟨z,hz,rfl⟩
    refine ⟨⟨z,hz.1,rfl⟩,?_⟩
    simpa only [mem_preimage,cornerChartPoint,ModelWithCorners.left_inv,Function.comp_apply] using hz.2
  · rintro ⟨⟨z,hz,rfl⟩,hq⟩
    refine ⟨z,⟨hz,?_⟩,rfl⟩
    simpa only [mem_preimage,cornerChartPoint,ModelWithCorners.left_inv,Function.comp_apply] using hq

theorem cornerChartMeasure_isometry_restrict_lintegral (b : Module.Basis ι ℝ E)
    (g : ∀ z : M,TangentSpace I z →L[ℝ] TangentSpace I z →L[ℝ] ℝ)
    (f : M ≃ₜ M) (p q : M)
    (hrho : ContinuousOn (chartMetricDensity I b g p) (chartAt H p).target)
    (h : M → ℝ≥0∞) (hh : Measurable h) :
    (∫⁻ z,h z ∂(cornerChartMeasure I μ b g p).restrict (f ⁻¹' (chartAt H q).source))=
      ∫⁻ w in cornerIsometryDomain I f p q,
        cornerChartDensity I b g p w * h (cornerChartPoint I p w) ∂μ := by
  have hq := ((chartAt H q).open_source.preimage f.continuous).measurableSet
  rw [←lintegral_indicator hq,
    cornerChartMeasure_lintegral I μ b g p hrho _ (hh.indicator hq)]
  calc
    _=∫⁻ w in cornerChartTarget I p,
        (cornerIsometryDomain I f p q).indicator
          (fun w => cornerChartDensity I b g p w * h (cornerChartPoint I p w)) w ∂μ := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem (cornerChartTarget_measurable I p)] with w hw
      by_cases hz : cornerChartPoint I p w∈f ⁻¹' (chartAt H q).source
      · have hd : w∈cornerIsometryDomain I f p q := by rw [cornerIsometryDomain_eq];exact ⟨hw,hz⟩
        simp only [indicator_of_mem hz,indicator_of_mem hd]
      · have hd : w∉cornerIsometryDomain I f p q := by rw [cornerIsometryDomain_eq];exact fun h => hz h.2
        simp only [indicator_of_notMem hz,indicator_of_notMem hd,mul_zero]
    _=_ := by
      rw [lintegral_indicator (cornerIsometryDomain_measurable I f p q),
        Measure.restrict_restrict (cornerIsometryDomain_measurable I f p q)]
      have hs : cornerIsometryDomain I f p q⊆cornerChartTarget I p := by
        rw [cornerIsometryDomain_eq];exact inter_subset_left
      rw [inter_eq_left.mpr hs]

theorem cornerChartMeasure_isometry_map (b : Module.Basis ι ℝ E)
    (f : M ≃ₜ M) (hf : ContMDiff I I ∞ f)
    (g : ∀ z : M,TangentSpace I z →L[ℝ] TangentSpace I z →L[ℝ] ℝ)
    (hg : ∀ z,∀ u v:TangentSpace I z,
      g (f z) (mfderiv I I f z u) (mfderiv I I f z v)=g z u v)
    (p q : M)
    (hp : ContinuousOn (chartMetricDensity I b g p) (chartAt H p).target)
    (hq : ContinuousOn (chartMetricDensity I b g q) (chartAt H q).target) :
    Measure.map f ((cornerChartMeasure I μ b g p).restrict (f ⁻¹' (chartAt H q).source))=
      (cornerChartMeasure I μ b g q).restrict (f.symm ⁻¹' (chartAt H p).source) := by
  apply Measure.ext_of_lintegral
  intro h hh
  rw [lintegral_map' hh.aemeasurable f.continuous.measurable.aemeasurable]
  rw [cornerChartMeasure_isometry_restrict_lintegral I μ b g f p q hp
    (fun z => h (f z)) (hh.comp f.continuous.measurable),
    cornerChartMeasure_isometry_restrict_lintegral I μ b g f.symm q p hq h hh]
  exact (cornerIsometry_metric_density_lintegral I μ b f hf g hg p q h).symm

#print axioms cornerChartMeasure_isometry_map
end KnotHolonomy.ContractRevision20261109.SourceCornerIsometryMeasure
