import KnotHolonomy.ContractRevision20261020.PositiveWeightChartMetric
import Mathlib.MeasureTheory.Measure.WithDensity

/-! The actual Riemannian chart pushforward has exactly the Euclidean null
sets on the same chart target. Strict positivity is derived from the given
metric and actual inverse-chart frame, not assumed as a new measure law. -/
noncomputable section
open Set Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold ENNReal
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.ContractRevision20261020.NativeMetricVolume
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013

variable {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d)
  (g : ASDGeometry.Metric G) (μ : ASDGeometry.VolumeMeasure G)
local instance : MeasurableSpace (ASDGeometry.Complement G) := borel (ASDGeometry.Complement G)

theorem actualChartDensity_aemeasurable (a : ASDGeometry.Complement G) :
    AEMeasurable (fun z => ENNReal.ofReal (Real.sqrt (ASDGeometry.chartMetricGram G g a z).det))
      ((volume : Measure (Model 4)).restrict (extChartAt (𝓡 4) a).target) := by
  have h := ENNReal.continuous_ofReal.comp_continuousOn
    (NativeMetricCoordinates.actualChartDensity_continuousOn g a)
  exact h.aemeasurable (isOpen_extChartAt_target (I := 𝓡 4) a).measurableSet

theorem actualChartDensity_ae_nonzero (a : ASDGeometry.Complement G) :
    ∀ᵐ z ∂((volume : Measure (Model 4)).restrict (extChartAt (𝓡 4) a).target),
      ENNReal.ofReal (Real.sqrt (ASDGeometry.chartMetricGram G g a z).det) ≠ 0 := by
  filter_upwards [ae_restrict_mem (isOpen_extChartAt_target (I := 𝓡 4) a).measurableSet] with z hz
  exact (ENNReal.ofReal_pos.mpr
    (NativeMetricCoordinates.actualChartDensity_pos g a z hz)).ne'

theorem actualChartMeasure_absolutelyContinuous
    (hμ : ASDGeometry.MetricVolumeCondition G g μ) (a : ASDGeometry.Complement G) :
    Measure.map (extChartAt (𝓡 4) a) (μ.restrict (extChartAt (𝓡 4) a).source) ≪
      (volume : Measure (Model 4)).restrict (extChartAt (𝓡 4) a).target := by
  rw [hμ a, restrict_withDensity (isOpen_extChartAt_target (I := 𝓡 4) a).measurableSet]
  exact withDensity_absolutelyContinuous _ _

theorem euclideanChartMeasure_absolutelyContinuous
    (hμ : ASDGeometry.MetricVolumeCondition G g μ) (a : ASDGeometry.Complement G) :
    (volume : Measure (Model 4)).restrict (extChartAt (𝓡 4) a).target ≪
      Measure.map (extChartAt (𝓡 4) a) (μ.restrict (extChartAt (𝓡 4) a).source) := by
  rw [hμ a, restrict_withDensity (isOpen_extChartAt_target (I := 𝓡 4) a).measurableSet]
  exact withDensity_absolutelyContinuous' (actualChartDensity_aemeasurable G g a)
    (actualChartDensity_ae_nonzero G g a)

theorem actualChartMeasure_ae_iff
    (hμ : ASDGeometry.MetricVolumeCondition G g μ) (a : ASDGeometry.Complement G)
    {β : Type*} (f h : Model 4 → β) :
    f =ᵐ[Measure.map (extChartAt (𝓡 4) a) (μ.restrict (extChartAt (𝓡 4) a).source)] h ↔
      f =ᵐ[(volume : Measure (Model 4)).restrict (extChartAt (𝓡 4) a).target] h := by
  constructor
  · exact (euclideanChartMeasure_absolutelyContinuous G g μ hμ a).ae_eq
  · exact (actualChartMeasure_absolutelyContinuous G g μ hμ a).ae_eq

theorem actualChartMeasure_null_iff
    (hμ : ASDGeometry.MetricVolumeCondition G g μ) (a : ASDGeometry.Complement G)
    (s : Set (Model 4)) :
    Measure.map (extChartAt (𝓡 4) a) (μ.restrict (extChartAt (𝓡 4) a).source) s = 0 ↔
      ((volume : Measure (Model 4)).restrict (extChartAt (𝓡 4) a).target) s = 0 :=
  ⟨fun hs => euclideanChartMeasure_absolutelyContinuous G g μ hμ a hs,
    fun hs => actualChartMeasure_absolutelyContinuous G g μ hμ a hs⟩

end KnotHolonomy.ContractRevision20261020.NativeMetricVolume
