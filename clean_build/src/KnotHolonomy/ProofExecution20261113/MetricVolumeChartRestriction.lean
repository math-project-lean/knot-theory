import KnotHolonomy.ProofExecution20261113.AdjointCoordinateDensity
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Measure.AEMeasurable
import Mathlib.MeasureTheory.Integral.Bochner.Basic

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
open scoped BigOperators Topology ContDiff Manifold Matrix

run_cmd do let err ← IO.getStderr; err.putStrLn "B45_BOUNDARY:BEGIN:NOT_PASS"; err.flush
namespace KnotHolonomy.ProofExecution20261113.MetricVolumeChartRestriction

run_cmd do let err ← IO.getStderr; err.putStrLn "B45_BOUNDARY:chart_aemeasurable_restrict_source:NOT_PASS"; err.flush
theorem chart_aemeasurable_restrict_source :
    ∀ {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}, letI := G.ambientCharts; letI := G.ambientManifold; letI : MeasurableSpace (ASDGeometry.Complement G) := borel _; ∀ (a : ASDGeometry.Complement G) (μ : ASDGeometry.VolumeMeasure G), AEMeasurable (extChartAt (𝓡 4) a) (μ.restrict (extChartAt (𝓡 4) a).source) := by
  intro K d G
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
  letI : BorelSpace (ASDGeometry.Complement G) := ⟨rfl⟩
  intro a μ
  exact (continuousOn_extChartAt (I := 𝓡 4) a).aemeasurable
    (isOpen_extChartAt_source a).measurableSet

run_cmd do let err ← IO.getStderr; err.putStrLn "B45_BOUNDARY:metricVolume_map_restrict_open:NOT_PASS"; err.flush
theorem metricVolume_map_restrict_open :
    ∀ {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}, letI := G.ambientCharts; letI := G.ambientManifold; letI : MeasurableSpace (ASDGeometry.Complement G) := borel _; ∀ (g : ASDGeometry.Metric G) (a : ASDGeometry.Complement G) (μ : ASDGeometry.VolumeMeasure G), ASDGeometry.MetricVolumeCondition G g μ → ∀ (V : Set (Model 4)), IsOpen V → V ⊆ (extChartAt (𝓡 4) a).target → MeasureTheory.Measure.map (extChartAt (𝓡 4) a) (μ.restrict ((extChartAt (𝓡 4) a).source ∩ (extChartAt (𝓡 4) a) ⁻¹' V)) = (((MeasureTheory.volume : MeasureTheory.Measure (Model 4)).restrict V).withDensity (fun z => ENNReal.ofReal (AdjointCoordinateDensity.density G g a z))) := by
  intro K d G
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
  letI : BorelSpace (ASDGeometry.Complement G) := ⟨rfl⟩
  intro g a μ hμ V hV hVT
  have he := chart_aemeasurable_restrict_source a μ
  have hm := Measure.restrict_map_of_aemeasurable he hV.measurableSet
  rw [Measure.restrict_restrict' (isOpen_extChartAt_source a).measurableSet,
    Set.inter_comm] at hm
  rw [← hm, AdjointCoordinateDensity.metricVolume_map_density g a μ hμ,
    MeasureTheory.restrict_withDensity hV.measurableSet,
    Measure.restrict_restrict_of_subset hVT]

run_cmd do let err ← IO.getStderr; err.putStrLn "B45_BOUNDARY:integral_metricVolume_chart_restrict_open:NOT_PASS"; err.flush
theorem integral_metricVolume_chart_restrict_open :
    ∀ {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}, letI := G.ambientCharts; letI := G.ambientManifold; letI : MeasurableSpace (ASDGeometry.Complement G) := borel _; ∀ (g : ASDGeometry.Metric G) (a : ASDGeometry.Complement G) (μ : ASDGeometry.VolumeMeasure G), ASDGeometry.MetricVolumeCondition G g μ → ∀ (V : Set (Model 4)), IsOpen V → V ⊆ (extChartAt (𝓡 4) a).target → ∀ (f : Model 4 → ℝ), AEStronglyMeasurable f (((MeasureTheory.volume : MeasureTheory.Measure (Model 4)).restrict V).withDensity (fun z => ENNReal.ofReal (AdjointCoordinateDensity.density G g a z))) → (∫ q, f ((extChartAt (𝓡 4) a) q) ∂(μ.restrict ((extChartAt (𝓡 4) a).source ∩ (extChartAt (𝓡 4) a) ⁻¹' V))) = ∫ z, f z ∂(((MeasureTheory.volume : MeasureTheory.Measure (Model 4)).restrict V).withDensity (fun z => ENNReal.ofReal (AdjointCoordinateDensity.density G g a z))) := by
  intro K d G
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
  letI : BorelSpace (ASDGeometry.Complement G) := ⟨rfl⟩
  intro g a μ hμ V hV hVT f hf
  have hm := metricVolume_map_restrict_open g a μ hμ V hV hVT
  have he : AEMeasurable (extChartAt (𝓡 4) a)
      (μ.restrict ((extChartAt (𝓡 4) a).source ∩
        (extChartAt (𝓡 4) a) ⁻¹' V)) :=
    (chart_aemeasurable_restrict_source a μ).mono_measure
      (Measure.restrict_mono_set μ inter_subset_left)
  have hf' : AEStronglyMeasurable f
      (Measure.map (extChartAt (𝓡 4) a)
        (μ.restrict ((extChartAt (𝓡 4) a).source ∩
          (extChartAt (𝓡 4) a) ⁻¹' V))) := by
    rw [hm]
    exact hf
  have hi := (integral_map he hf').symm
  rw [hm] at hi
  exact hi

run_cmd do let err ← IO.getStderr; err.putStrLn "B45_BOUNDARY:SOURCE_EOF:NOT_PASS"; err.flush
end KnotHolonomy.ProofExecution20261113.MetricVolumeChartRestriction
