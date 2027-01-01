import KnotHolonomy.ContractRevision20261109.SourceCornerChartMeasure
import KnotHolonomy.ContractRevision20261109.SourceOpenCoverMeasureUnique

/-! Null sets for the SAME density measure in its actual full corner
charts. The density is absolutely continuous even on the boundary. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
open Set Function Filter Topology Manifold Bundle MeasureTheory
open scoped Topology Manifold ContDiff ENNReal
namespace KnotHolonomy.ContractRevision20261109.SourceCornerChartNullMeasure
open SourceChartMetricDensity SourceCornerChartMeasure SourceOpenCoverMeasureUnique

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [MeasurableSpace E] [BorelSpace E]
variable {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [MeasurableSpace M] [BorelSpace M]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem cornerChartMeasure_zero_of_null_preimage (μ : Measure E) (b : Module.Basis ι ℝ E)
    (g : ∀ z : M,TangentSpace I z →L[ℝ] TangentSpace I z →L[ℝ] ℝ)
    (p : M) (A : Set M) (hA : MeasurableSet A)
    (hnull : (μ.restrict (cornerChartTarget I p)) ((cornerChartPoint I p)⁻¹' A)=0) :
    cornerChartMeasure I μ b g p A=0 := by
  have hi := cornerChartPoint_aemeasurable I μ p
  have hid := hi.mono_ac
    (withDensity_absolutelyContinuous (μ.restrict (cornerChartTarget I p)) (cornerChartDensity I b g p))
  rw [cornerChartMeasure,Measure.map_apply_of_aemeasurable hid hA]
  exact withDensity_absolutelyContinuous _ _ hnull

theorem cornerChartMeasure_zero_of_null_set (μ : Measure E) (b : Module.Basis ι ℝ E)
    (g : ∀ z : M,TangentSpace I z →L[ℝ] TangentSpace I z →L[ℝ] ℝ)
    (p : M) (A : Set M) (hA : MeasurableSet A) (Z : Set E) (hZ : μ Z=0)
    (hsub : ∀ w∈cornerChartTarget I p,cornerChartPoint I p w∈A→w∈Z) :
    cornerChartMeasure I μ b g p A=0 := by
  apply cornerChartMeasure_zero_of_null_preimage I μ b g p A hA
  rw [Measure.restrict_apply' (cornerChartTarget_measurable I p)]
  apply measure_mono_null (t := Z) _ hZ
  exact fun w hw => hsub w hw.2 hw.1

variable [FiniteDimensional ℝ E] [T2Space M] [CompactSpace M]

include I in
theorem measure_zero_of_all_chart_zero (σ : Measure M) (A : Set M) (hA : MeasurableSet A)
    (hlocal : ∀ p : M,(σ.restrict (chartAt H p).source) A=0) : σ A=0 := by
  apply Measure.restrict_eq_zero.mp
  apply measure_eq_of_restrict_point_cover I (fun p : M => (chartAt H p).source)
    (fun p => (chartAt H p).open_source) (mem_chart_source H) (σ.restrict A) 0
  intro p
  rw [Measure.restrict_restrict (chartAt H p).open_source.measurableSet,
    inter_comm,←Measure.restrict_restrict hA]
  rw [Measure.restrict_eq_zero.mpr (hlocal p)]
  exact (Measure.restrict_zero _).symm

#print axioms cornerChartMeasure_zero_of_null_set
#print axioms measure_zero_of_all_chart_zero
end KnotHolonomy.ContractRevision20261109.SourceCornerChartNullMeasure
