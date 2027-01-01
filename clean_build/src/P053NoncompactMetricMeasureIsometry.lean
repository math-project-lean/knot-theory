import KnotHolonomy.ContractRevision20261109.SourceGlobalMetricMeasureIsometry
import P053LocalMeasureUniqueness

/-! The original local metric change-of-variables argument on a Lindelöf
manifold. The unchanged corner-chart measure proof is glued over a
countable open subcover, so compactness of the whole carrier is unnecessary. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000
set_option maxRecDepth 4096
open Set Function MeasureTheory Manifold
open scoped Topology Manifold ContDiff
open KnotHolonomy.ContractRevision20261109
open SourceChartMetricDensity SourceCornerChartMeasure SourceCornerIsometryMeasure
namespace P053.NoncompactMetricMeasureIsometry
universe u v w r
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {H : Type v} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type w} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [T2Space M] [LindelofSpace M]
  {ι : Type r} [Fintype ι] [DecidableEq ι]
  (μ : Measure E) [μ.IsAddHaarMeasure] (b : Module.Basis ι ℝ E)
  (f : M ≃ₜ M) (hf : ContMDiff I I ∞ f)
  (g : (z : M) → TangentSpace I z →L[ℝ] TangentSpace I z →L[ℝ] ℝ)
  (hg : ∀ z u v, g (f z) (mfderiv I I f z u) (mfderiv I I f z v) = g z u v)
  (hrho : ∀ p, ContinuousOn (chartMetricDensity I b g p) (chartAt H p).target)
  (σ : Measure M)
  (hσ : ∀ p, σ.restrict (chartAt H p).source = cornerChartMeasure I μ b g p)

include hf hg hrho hσ in
theorem global_chart_density_map_isometry : Measure.map f σ = σ := by
  let U : M → Set M := fun q => (chartAt H q).source ∩ f.symm ⁻¹' (chartAt H (f.symm q)).source
  have hU (q : M) : IsOpen (U q) :=
    (chartAt H q).open_source.inter ((chartAt H (f.symm q)).open_source.preimage f.symm.continuous)
  apply P053.LocalMeasureUniqueness.of_open_cover (Measure.map f σ) σ U hU
    (fun q => ⟨q,mem_chart_source H q,mem_chart_source H (f.symm q)⟩)
  intro q
  let p := f.symm q
  have hp : MeasurableSet (chartAt H p).source := (chartAt H p).open_source.measurableSet
  have hq : MeasurableSet (chartAt H q).source := (chartAt H q).open_source.measurableSet
  have hpre : f ⁻¹' U q = f ⁻¹' (chartAt H q).source ∩ (chartAt H p).source := by
    ext z
    simp only [U,p,mem_preimage,mem_inter_iff,Homeomorph.symm_apply_apply]
  calc
    (Measure.map f σ).restrict (U q) =
        Measure.map f (σ.restrict (f ⁻¹' (chartAt H q).source ∩ (chartAt H p).source)) := by
      rw [Measure.restrict_map f.measurable (hU q).measurableSet,hpre]
    _ = Measure.map f ((σ.restrict (chartAt H p).source).restrict (f ⁻¹' (chartAt H q).source)) := by
      rw [Measure.restrict_restrict (f.measurable hq)]
    _ = Measure.map f ((cornerChartMeasure I μ b g p).restrict (f ⁻¹' (chartAt H q).source)) := by
      rw [hσ p]
    _ = (cornerChartMeasure I μ b g q).restrict (f.symm ⁻¹' (chartAt H p).source) :=
      cornerChartMeasure_isometry_map I μ b f hf g hg p q (hrho p) (hrho q)
    _ = (σ.restrict (chartAt H q).source).restrict (f.symm ⁻¹' (chartAt H p).source) := by
      rw [hσ q]
    _ = σ.restrict (U q) := by
      rw [Measure.restrict_restrict (f.symm.measurable hp),inter_comm]

#print axioms global_chart_density_map_isometry
end P053.NoncompactMetricMeasureIsometry
