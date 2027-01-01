import P053PartialChartMeasureGlue
import P053MetricDensityChange
import LocalPair
import P053E29AuxiliaryNativeMeasure

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

namespace Knot036.Tail

open Set Function MeasureTheory Manifold
open scoped Manifold ContDiff
open Knot036.Chart
open KnotHolonomy.ContractRevision20261109
open KnotHolonomy.ContractRevision20261117.SourceForward0306

def metricVolume (g : Plane → Plane →L[ℝ] Plane →L[ℝ] ℝ)
    (U : Set Plane) : Measure Plane :=
  (volume.restrict U).withDensity (fun z =>
    ENNReal.ofReal (SourcePositiveMetricGram.metricDensity
      (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis (g z)))

private def fullMetricVolume (g : Plane → Plane →L[ℝ] Plane →L[ℝ] ℝ) :
    Measure Plane :=
  volume.withDensity (fun z =>
    ENNReal.ofReal (SourcePositiveMetricGram.metricDensity
      (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis (g z)))

private theorem metricVolume_eq_restrict
    (g : Plane → Plane →L[ℝ] Plane →L[ℝ] ℝ) {U : Set Plane} (hU : IsOpen U) :
    metricVolume g U = (fullMetricVolume g).restrict U := by
  unfold metricVolume fullMetricVolume
  exact (restrict_withDensity hU.measurableSet _).symm

/-- Metric change of coordinates on an open chart covered by charts with
prescribed inverse measure transport. -/
theorem metric_cover
    {M ι : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
    [ChartedSpace Plane M]
    (C : ι → PartialDiffeomorph 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) M Plane ∞)
    (e : PartialDiffeomorph 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) M Plane ∞)
    (μ : Measure M)
    (g : ι → Plane → Plane →L[ℝ] Plane →L[ℝ] ℝ)
    (h : Plane → Plane →L[ℝ] Plane →L[ℝ] ℝ)
    (hc : ∀ p ∈ e.source, ∃ i, p ∈ (C i).source)
    (hm : ∀ i, Measure.map (C i).symm (metricVolume (g i) (C i).target) =
      μ.restrict (C i).source)
    (he : ∀ i, let a := (C i).symm.trans e
      ∀ z ∈ a.source, ∀ v w,
        h (a z) (fderiv ℝ a z v) (fderiv ℝ a z w) = g i z v w) :
    Measure.map e.symm (metricVolume h e.target) = μ.restrict e.source := by
  let e₀ := e.toOpenPartialHomeomorph
  let C₀ : ι → OpenPartialHomeomorph M Plane := fun i => (C i).toOpenPartialHomeomorph
  have hforward :
      Measure.map e₀ (μ.restrict e₀.source) = (fullMetricVolume h).restrict e₀.target := by
    refine P053.PartialChartMeasureGlue.transport_of_chart_cover e₀ C₀ μ
      (fullMetricVolume h) (fun i => fullMetricVolume (g i)) hc ?_ ?_
    · intro i
      change Measure.map (C i).symm ((fullMetricVolume (g i)).restrict (C i).target) =
        μ.restrict (C i).source
      rw [← metricVolume_eq_restrict (g i) (C i).open_target]
      exact hm i
    · intro i
      let a := (C i).symm.trans e
      change Measure.map a ((fullMetricVolume (g i)).restrict a.source) =
        (fullMetricVolume h).restrict a.target
      rw [← metricVolume_eq_restrict (g i) a.open_source]
      exact P053.MetricDensityChange.pushforward a (g i) h (he i)
  have hinverse :=
    P053.PartialChartMeasure.inverse_map_restrict e₀ μ e₀.target e₀.open_target Subset.rfl
  rw [hforward, Measure.restrict_restrict e₀.open_target.measurableSet, inter_self,
    e₀.symm_image_target_eq_source] at hinverse
  change Measure.map e.symm ((fullMetricVolume h).restrict e.target) =
    μ.restrict e.source at hinverse
  rw [metricVolume_eq_restrict h e.open_target]
  exact hinverse

#print axioms metricVolume
#print axioms metric_cover

end Knot036.Tail
