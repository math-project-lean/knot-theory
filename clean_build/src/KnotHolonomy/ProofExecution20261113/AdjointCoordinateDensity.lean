import KnotHolonomy.FullContracts20261013.ASDGeometry
import KnotHolonomy.ProofExecution20261113.ChartLeviCivita
import Mathlib.Analysis.SpecialFunctions.Sqrt

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
open Set
open Function
open Bundle
open Manifold
open MeasureTheory
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.FullContracts20261013.CovariantSobolev
open KnotHolonomy.ProofExecution20261113.ChartMetricCoefficients
open KnotHolonomy.ProofExecution20261113.ChartLeviCivita
open scoped BigOperators Topology ContDiff Manifold Matrix

run_cmd do let err ← IO.getStderr; err.putStrLn "B39_BOUNDARY:BEGIN:NOT_PASS"; err.flush
namespace KnotHolonomy.ProofExecution20261113.AdjointCoordinateDensity

def density {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d)
    (g : ASDGeometry.Metric G) (a : ASDGeometry.Complement G) : Model 4 → ℝ :=
  fun z => Real.sqrt (ASDGeometry.chartMetricGram G g a z).det

run_cmd do let err ← IO.getStderr; err.putStrLn "B39_BOUNDARY:GRAM:NOT_PASS"; err.flush
theorem chartMetricGram_eq_chartMetric :
    ∀ {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}, letI := G.ambientCharts; letI := G.ambientManifold; letI : MeasurableSpace (ASDGeometry.Complement G) := borel _; ∀ (g : ASDGeometry.Metric G) (a : ASDGeometry.Complement G), ASDGeometry.chartMetricGram G g a = CovariantSobolev.chartMetric g a := by
  intro K d G
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
  intro g a
  rfl

theorem density_full_value :
    ∀ {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}, letI := G.ambientCharts; letI := G.ambientManifold; letI : MeasurableSpace (ASDGeometry.Complement G) := borel _; ∀ (g : ASDGeometry.Metric G) (a : ASDGeometry.Complement G), density G g a = (fun z : Model 4 => Real.sqrt (ASDGeometry.chartMetricGram G g a z).det) := by
  intro K d G
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
  intro g a
  rfl

run_cmd do let err ← IO.getStderr; err.putStrLn "B39_BOUNDARY:POSITIVITY:NOT_PASS"; err.flush
theorem density_pos :
    ∀ {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}, letI := G.ambientCharts; letI := G.ambientManifold; letI : MeasurableSpace (ASDGeometry.Complement G) := borel _; ∀ (g : ASDGeometry.Metric G) (a : ASDGeometry.Complement G), ∀ (z : Model 4), z ∈ (extChartAt (𝓡 4) a).target → 0 < density G g a z := by
  intro K d G
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
  intro g a z hz
  apply Real.sqrt_pos.2
  change 0 < (CovariantSobolev.chartMetric g a z).det
  exact (chartMetric_posDef g a z hz).det_pos

run_cmd do let err ← IO.getStderr; err.putStrLn "B39_BOUNDARY:SMOOTHNESS:NOT_PASS"; err.flush
theorem density_contDiffOn :
    ∀ {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}, letI := G.ambientCharts; letI := G.ambientManifold; letI : MeasurableSpace (ASDGeometry.Complement G) := borel _; ∀ (g : ASDGeometry.Metric G) (a : ASDGeometry.Complement G), ContDiffOn ℝ ∞ (density G g a) (extChartAt (𝓡 4) a).target := by
  intro K d G
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
  intro g a
  have hd : ContDiffOn ℝ ∞ (fun z : Model 4 => (CovariantSobolev.chartMetric g a z).det)
      (extChartAt (𝓡 4) a).target := by
    simp_rw [Matrix.det_apply']
    apply ContDiffOn.sum
    intro σ hσ
    apply ContDiffOn.mul contDiffOn_const
    apply contDiffOn_prod
    intro i hi
    exact chartMetric_smooth g a (σ i) i
  change ContDiffOn ℝ ∞ (fun z : Model 4 => Real.sqrt (CovariantSobolev.chartMetric g a z).det) _
  apply hd.sqrt
  intro z hz
  exact ne_of_gt (chartMetric_posDef g a z hz).det_pos

run_cmd do let err ← IO.getStderr; err.putStrLn "B39_BOUNDARY:VOLUME:NOT_PASS"; err.flush
theorem metricVolume_map_density :
    ∀ {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}, letI := G.ambientCharts; letI := G.ambientManifold; letI : MeasurableSpace (ASDGeometry.Complement G) := borel _; ∀ (g : ASDGeometry.Metric G) (a : ASDGeometry.Complement G), ∀ (μ : ASDGeometry.VolumeMeasure G), ASDGeometry.MetricVolumeCondition G g μ → MeasureTheory.Measure.map (extChartAt (𝓡 4) a) (μ.restrict (extChartAt (𝓡 4) a).source) = ((MeasureTheory.volume : MeasureTheory.Measure (Model 4)).restrict (extChartAt (𝓡 4) a).target).withDensity (fun z => ENNReal.ofReal (density G g a z)) := by
  intro K d G
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
  intro g a μ hμ
  have h := hμ a
  rw [MeasureTheory.restrict_withDensity (isOpen_extChartAt_target a).measurableSet] at h
  exact h

run_cmd do let err ← IO.getStderr; err.putStrLn "B39_BOUNDARY:SOURCE_EOF:NOT_PASS"; err.flush
end KnotHolonomy.ProofExecution20261113.AdjointCoordinateDensity
