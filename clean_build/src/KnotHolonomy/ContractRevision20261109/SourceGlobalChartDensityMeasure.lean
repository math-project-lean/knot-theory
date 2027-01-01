import KnotHolonomy.ContractRevision20261109.SourceCornerMeasureConsistency
import KnotHolonomy.ContractRevision20261109.SourceFiniteDensityMeasureGluing
import KnotHolonomy.ContractRevision20261109.SourceFiniteChartMeasurePartition

/-! A global Borel measure whose local restrictions are the actual
corner-chart density measures. The finite partition and every overlap
identity are supplied internally from compactness and the same metric. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold Filter Topology Bundle MeasureTheory
open scoped Topology Manifold ContDiff ENNReal BigOperators
namespace KnotHolonomy.ContractRevision20261109.SourceGlobalChartDensityMeasure
open SourceChartMetricDensity SourceCornerChartMeasure SourceCornerMeasureConsistency
open SourceFiniteDensityMeasureGluing SourceFiniteChartMeasurePartition

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable [MeasurableSpace E] [BorelSpace E]
variable {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable (μ : Measure E) [μ.IsAddHaarMeasure]

theorem exists_global_chart_density_measure (b : Module.Basis ι ℝ E)
    (g : ∀ z : M,TangentSpace I z →L[ℝ] TangentSpace I z →L[ℝ] ℝ)
    (hrho : ∀ p,ContinuousOn (chartMetricDensity I b g p) (chartAt H p).target) :
    ∃ σ : Measure M, ∀ p : M,
      σ.restrict (chartAt H p).source=cornerChartMeasure I μ b g p := by
  classical
  obtain ⟨t,ρ,hρ⟩ := exists_finite_chart_partition (M := M) I
  let ν : M → Measure M := cornerChartMeasure I μ b g
  let points : {p : M // p∈t} → M := Subtype.val
  let χ := chartPartitionDensity I ρ
  refine ⟨finiteDensityMeasure ν points χ,?_⟩
  intro q
  apply finiteDensityMeasure_restrict ν (fun p => (chartAt H p).source) points χ q
  · intro p;exact (chartAt H p).open_source.measurableSet
  · intro i;exact chartPartitionDensity_measurable I ρ i
  · intro i z hz;exact chartPartitionDensity_zero I ρ hρ i z hz
  · intro z;exact chartPartitionDensity_sum I ρ z
  · intro i
    exact cornerChartMeasure_consistent I μ b g i.val q (hrho i.val) (hrho q)

#print axioms exists_global_chart_density_measure
end KnotHolonomy.ContractRevision20261109.SourceGlobalChartDensityMeasure
