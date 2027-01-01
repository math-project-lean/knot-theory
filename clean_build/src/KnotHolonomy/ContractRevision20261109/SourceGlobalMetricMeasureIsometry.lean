import KnotHolonomy.ContractRevision20261109.SourceCornerIsometryMeasure
import KnotHolonomy.ContractRevision20261109.SourceOpenCoverMeasureUnique

/-! The same globally glued metric measure is preserved by the actual
smooth metric isometry. Each local equality is proved on the original
physical overlap; a finite open-cover partition supplies global equality. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold Filter Topology Bundle MeasureTheory
open scoped Topology Manifold ContDiff ENNReal
namespace KnotHolonomy.ContractRevision20261109.SourceGlobalMetricMeasureIsometry
open SourceChartMetricDensity SourceCornerChartMeasure SourceCornerIsometryMeasure
open SourceOpenCoverMeasureUnique

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable [MeasurableSpace E] [BorelSpace E]
variable {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable (μ : Measure E) [μ.IsAddHaarMeasure]

theorem global_chart_density_map_isometry (b : Module.Basis ι ℝ E)
    (f : M ≃ₜ M) (hf : ContMDiff I I ∞ f)
    (g : ∀ z : M,TangentSpace I z →L[ℝ] TangentSpace I z →L[ℝ] ℝ)
    (hg : ∀ z,∀ u v:TangentSpace I z,
      g (f z) (mfderiv I I f z u) (mfderiv I I f z v)=g z u v)
    (hrho : ∀ p,ContinuousOn (chartMetricDensity I b g p) (chartAt H p).target)
    (σ : Measure M) (hσ : ∀ p,σ.restrict (chartAt H p).source=cornerChartMeasure I μ b g p) :
    Measure.map f σ=σ := by
  let U : M → Set M := fun q => (chartAt H q).source ∩ f.symm ⁻¹' (chartAt H (f.symm q)).source
  have hU : ∀ q,IsOpen (U q) := fun q =>
    (chartAt H q).open_source.inter ((chartAt H (f.symm q)).open_source.preimage f.symm.continuous)
  have hcover : ∀ q,q∈U q := fun q => ⟨mem_chart_source H q,mem_chart_source H (f.symm q)⟩
  apply measure_eq_of_restrict_point_cover I U hU hcover
  intro q
  let p := f.symm q
  have hp := (chartAt H p).open_source.measurableSet
  have hq := (chartAt H q).open_source.measurableSet
  have hpre : f ⁻¹' U q=(f ⁻¹' (chartAt H q).source) ∩ (chartAt H p).source := by
    ext z
    simp only [U,p,mem_preimage,mem_inter_iff,f.symm_apply_apply]
  calc
    (Measure.map f σ).restrict (U q)=Measure.map f (σ.restrict
        ((f ⁻¹' (chartAt H q).source) ∩ (chartAt H p).source)) := by
          rw [Measure.restrict_map f.continuous.measurable (hU q).measurableSet,hpre]
    _=Measure.map f ((σ.restrict (chartAt H p).source).restrict (f ⁻¹' (chartAt H q).source)) := by
      rw [Measure.restrict_restrict (f.continuous.measurable hq)]
    _=Measure.map f ((cornerChartMeasure I μ b g p).restrict (f ⁻¹' (chartAt H q).source)) := by
      rw [hσ p]
    _=(cornerChartMeasure I μ b g q).restrict (f.symm ⁻¹' (chartAt H p).source) :=
      cornerChartMeasure_isometry_map I μ b f hf g hg p q (hrho p) (hrho q)
    _=(σ.restrict (chartAt H q).source).restrict (f.symm ⁻¹' (chartAt H p).source) := by
      rw [hσ q]
    _=σ.restrict (U q) := by
      rw [Measure.restrict_restrict (f.symm.continuous.measurable hp)]
      change σ.restrict ((f.symm ⁻¹' (chartAt H p).source) ∩ (chartAt H q).source)=
        σ.restrict ((chartAt H q).source ∩ f.symm ⁻¹' (chartAt H p).source)
      rw [inter_comm]

#print axioms global_chart_density_map_isometry
end KnotHolonomy.ContractRevision20261109.SourceGlobalMetricMeasureIsometry
