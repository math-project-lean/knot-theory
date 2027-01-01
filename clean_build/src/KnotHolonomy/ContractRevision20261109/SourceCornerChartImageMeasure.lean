import KnotHolonomy.ContractRevision20261109.SourceCornerChartMeasure

/-! Exact measure of measurable images in the SAME original chart.
Only the true chart target is used; chart inverse totalizations outside
that target never enter the measure identity. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology Manifold Bundle MeasureTheory
open scoped Topology Manifold ContDiff ENNReal
namespace KnotHolonomy.ContractRevision20261109.SourceCornerChartImageMeasure
open SourceCornerChartMeasure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [MeasurableSpace E] [BorelSpace E]
variable {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [MeasurableSpace M] [BorelSpace M]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem cornerChartPoint_injOn (p : M) :
    InjOn (cornerChartPoint I p) (cornerChartTarget I p) := by
  rintro w ⟨z,hz,rfl⟩ v ⟨q,hq,rfl⟩ he
  have h : (chartAt H p).symm z=(chartAt H p).symm q := by
    simpa only [cornerChartPoint,ModelWithCorners.left_inv] using he
  exact congrArg I ((chartAt H p).symm.injOn hz hq h)

theorem cornerChartMeasure_image (μ : Measure E) (b : Module.Basis ι ℝ E)
    (g : ∀ z:M,TangentSpace I z →L[ℝ] TangentSpace I z →L[ℝ] ℝ)
    (p : M) (Q : Set E) (hQ : MeasurableSet Q) (hQt : Q⊆cornerChartTarget I p)
    (hIm : MeasurableSet (cornerChartPoint I p '' Q)) :
    cornerChartMeasure I μ b g p (cornerChartPoint I p '' Q)=
      ∫⁻ w in Q,cornerChartDensity I b g p w ∂μ := by
  have ht := cornerChartTarget_measurable I p
  have hid := (cornerChartPoint_aemeasurable I μ p).mono_ac
    (withDensity_absolutelyContinuous (μ.restrict (cornerChartTarget I p))
      (cornerChartDensity I b g p))
  have hpre : (cornerChartPoint I p ⁻¹' (cornerChartPoint I p '' Q)) ∩
      cornerChartTarget I p=Q := by
    ext w
    constructor
    · rintro ⟨⟨v,hv,he⟩,hw⟩
      exact (cornerChartPoint_injOn I p (hQt hv) hw he) ▸ hv
    · intro hw
      exact ⟨⟨w,hw,rfl⟩,hQt hw⟩
  rw [cornerChartMeasure,Measure.map_apply_of_aemeasurable hid hIm,
    ←restrict_withDensity ht,Measure.restrict_apply' ht,hpre,withDensity_apply _ hQ]

theorem metricMeasure_chart_image (μ : Measure E) (b : Module.Basis ι ℝ E)
    (g : ∀ z:M,TangentSpace I z →L[ℝ] TangentSpace I z →L[ℝ] ℝ)
    (σ : Measure M) (p : M)
    (hσ : σ.restrict (chartAt H p).source=cornerChartMeasure I μ b g p)
    (Q : Set E) (hQ : MeasurableSet Q) (hQt : Q⊆cornerChartTarget I p)
    (hIm : MeasurableSet (cornerChartPoint I p '' Q)) :
    σ (cornerChartPoint I p '' Q)=∫⁻ w in Q,cornerChartDensity I b g p w ∂μ := by
  have hs : cornerChartPoint I p '' Q⊆(chartAt H p).source := by
    rintro z ⟨w,hw,rfl⟩
    exact cornerChartPoint_mem_source I p (hQt hw)
  have he := congrArg (fun μ:Measure M=>μ (cornerChartPoint I p '' Q)) hσ
  rw [Measure.restrict_apply hIm,inter_eq_left.mpr hs,
    cornerChartMeasure_image I μ b g p Q hQ hQt hIm] at he
  exact he

#print axioms metricMeasure_chart_image
end KnotHolonomy.ContractRevision20261109.SourceCornerChartImageMeasure
