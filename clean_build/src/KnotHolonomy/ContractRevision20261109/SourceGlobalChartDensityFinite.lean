import KnotHolonomy.ContractRevision20261109.SourceCornerCompactMeasure
import KnotHolonomy.ContractRevision20261109.SourceFiniteChartMeasurePartition
import KnotHolonomy.ContractRevision20261109.SourceMeasurePartitionReconstruction

/-! The very same global chart-density measure is finite on a compact
manifold with corners. The partition is chosen internally; each term is
bounded by the actual compact chart support and the actual continuous
density there. Uniqueness holds among all measures with these local restrictions. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
open Set Function Manifold Filter Topology Bundle MeasureTheory
open scoped Topology Manifold ContDiff ENNReal BigOperators
namespace KnotHolonomy.ContractRevision20261109.SourceGlobalChartDensityFinite
open SourceChartMetricDensity SourceCornerChartMeasure SourceCornerCompactMeasure
open SourceFiniteDensityMeasureGluing SourceFiniteChartMeasurePartition
open SourceMeasurePartitionReconstruction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable [MeasurableSpace E] [BorelSpace E]
variable {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable (μ : Measure E) [IsFiniteMeasureOnCompacts μ]

 theorem chartPartition_weighted_measure_lt_top (b : Module.Basis ι ℝ E)
    (g : ∀ z : M,TangentSpace I z →L[ℝ] TangentSpace I z →L[ℝ] ℝ)
    (hrho : ∀ p,ContinuousOn (chartMetricDensity I b g p) (chartAt H p).target)
    {t : Finset M} (ρ : SmoothPartitionOfUnity {p : M // p∈t} I M univ)
    (hρ : ρ.IsSubordinate (fun p => (chartAt H p.val).source)) (i : {p : M // p∈t}) :
    ((cornerChartMeasure I μ b g i.val).withDensity (chartPartitionDensity I ρ i)) univ
      < (⊤ : ℝ≥0∞) := by
  let K : Set M := tsupport (ρ i)
  have hK : IsCompact K := (isClosed_tsupport (ρ i)).isCompact
  have hKmeas : MeasurableSet K := hK.isClosed.measurableSet
  have hbound : chartPartitionDensity I ρ i ≤ K.indicator (fun _ => (1 : ℝ≥0∞)) := by
    intro z
    by_cases hz : z∈K
    · rw [indicator_of_mem hz]
      change ENNReal.ofReal (ρ i z)≤1
      simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal (ρ.le_one i z)
    · have hzero : ρ i z=0 := by
        by_contra hne
        exact hz (subset_tsupport _ (mem_support.mpr hne))
      simp only [indicator_of_notMem hz,chartPartitionDensity,hzero,ENNReal.ofReal_zero,le_refl]
  calc
    ((cornerChartMeasure I μ b g i.val).withDensity (chartPartitionDensity I ρ i)) univ
      = ∫⁻ z,chartPartitionDensity I ρ i z ∂(cornerChartMeasure I μ b g i.val) := by
          rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
    _ ≤ ∫⁻ z,K.indicator (fun _ => (1 : ℝ≥0∞)) z ∂(cornerChartMeasure I μ b g i.val) :=
      lintegral_mono hbound
    _ = cornerChartMeasure I μ b g i.val K := by
      rw [lintegral_indicator hKmeas,lintegral_one,Measure.restrict_apply_univ]
    _ < (⊤ : ℝ≥0∞) := cornerChartMeasure_compact_lt_top I μ b g i.val (hrho i.val) K hK (hρ i)

theorem global_chart_density_isFinite (b : Module.Basis ι ℝ E)
    (g : ∀ z : M,TangentSpace I z →L[ℝ] TangentSpace I z →L[ℝ] ℝ)
    (hrho : ∀ p,ContinuousOn (chartMetricDensity I b g p) (chartAt H p).target)
    (σ : Measure M) (hσ : ∀ p,σ.restrict (chartAt H p).source=cornerChartMeasure I μ b g p) :
    IsFiniteMeasure σ := by
  classical
  obtain ⟨t,ρ,hρ⟩ := exists_finite_chart_partition (M := M) I
  let ν : M → Measure M := cornerChartMeasure I μ b g
  let points : {p : M // p∈t} → M := Subtype.val
  let χ := chartPartitionDensity I ρ
  have he : σ=finiteDensityMeasure ν points χ :=
    measure_eq_finiteDensityMeasure σ ν (fun p => (chartAt H p).source) points χ
      (fun p => (chartAt H p).open_source.measurableSet)
      (fun i => chartPartitionDensity_measurable I ρ i)
      (fun i z hz => chartPartitionDensity_zero I ρ hρ i z hz)
      (fun z => chartPartitionDensity_sum I ρ z) (fun i => hσ i.val)
  refine ⟨?_⟩
  rw [he,finiteDensityMeasure,Measure.sum_apply _ MeasurableSet.univ,tsum_fintype]
  exact ENNReal.sum_lt_top.mpr (fun i _ => chartPartition_weighted_measure_lt_top I μ b g hrho ρ hρ i)

omit [BorelSpace E] [IsFiniteMeasureOnCompacts μ] in
theorem global_chart_density_unique (b : Module.Basis ι ℝ E)
    (g : ∀ z : M,TangentSpace I z →L[ℝ] TangentSpace I z →L[ℝ] ℝ)
    (σ τ : Measure M)
    (hσ : ∀ p,σ.restrict (chartAt H p).source=cornerChartMeasure I μ b g p)
    (hτ : ∀ p,τ.restrict (chartAt H p).source=cornerChartMeasure I μ b g p) : σ=τ := by
  classical
  obtain ⟨t,ρ,hρ⟩ := exists_finite_chart_partition (M := M) I
  let ν : M → Measure M := cornerChartMeasure I μ b g
  let points : {p : M // p∈t} → M := Subtype.val
  let χ := chartPartitionDensity I ρ
  have he : ∀ ζ : Measure M,(∀ p,ζ.restrict (chartAt H p).source=ν p)→
      ζ=finiteDensityMeasure ν points χ := by
    intro ζ hζ
    exact measure_eq_finiteDensityMeasure ζ ν (fun p => (chartAt H p).source) points χ
      (fun p => (chartAt H p).open_source.measurableSet)
      (fun i => chartPartitionDensity_measurable I ρ i)
      (fun i z hz => chartPartitionDensity_zero I ρ hρ i z hz)
      (fun z => chartPartitionDensity_sum I ρ z) (fun i => hζ i.val)
  exact (he σ hσ).trans (he τ hτ).symm

#print axioms global_chart_density_isFinite
#print axioms global_chart_density_unique
end KnotHolonomy.ContractRevision20261109.SourceGlobalChartDensityFinite
