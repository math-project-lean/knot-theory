import KnotHolonomy.Dots.Development.SphereIntegration.ChartDensity
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Bochner integration and actual integrability in the established native
sphere measure, with the same proved coordinate density. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function MeasureTheory Metric
open scoped ENNReal

namespace KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Geometry KnotHolonomy.Unknotting.KnotType KnotHolonomy.Unknotting

theorem orientedChart_range :
    range OrientedSphereChart.chartMap = {SphereChart.northPole}ᶜ := by
  ext p
  constructor
  · rintro ⟨x, rfl⟩
    exact orientedChart_ne_north x
  · intro hp
    exact ⟨orientedChartInverse p, orientedChart_right_inv p hp⟩

theorem orientedChart_measurableEmbedding : MeasurableEmbedding OrientedSphereChart.chartMap := by
  apply OrientedSphereChart.chartMap_isEmbedding.measurableEmbedding
  rw [orientedChart_range]
  exact (measurableSet_singleton _).compl

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Exact integrability equivalence, without silently assuming a coordinate
integral is finite or confusing Euclidean and max-coordinate norms. -/
theorem toSphere_integrable_iff_orientedChart (f : S3 → V) :
    Integrable f (volume : Measure E4).toSphere ↔
      Integrable (fun x : R3 => chartDensity x • f (OrientedSphereChart.chartMap x)) := by
  rw [toSphere_eq_map_orientedChart, orientedChart_measurableEmbedding.integrable_map_iff,
    integrable_withDensity_iff_integrable_smul'
      chartDensity_continuous.measurable.ennreal_ofReal
      (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  simp only [ENNReal.toReal_ofReal (le_of_lt (chartDensity_pos _)), Function.comp_apply]

/-- The actual vector-valued coordinate integration formula. Lean's Bochner
integral has its usual zero convention when the integrand is not integrable;
the companion equivalence above states the genuine integrability condition. -/
theorem toSphere_integral_orientedChart (f : S3 → V) :
    (∫ p, f p ∂(volume : Measure E4).toSphere) =
      ∫ x : R3, chartDensity x • f (OrientedSphereChart.chartMap x) := by
  rw [toSphere_eq_map_orientedChart, orientedChart_measurableEmbedding.integral_map,
    integral_withDensity_eq_integral_toReal_smul
      chartDensity_continuous.measurable.ennreal_ofReal
      (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  simp only [ENNReal.toReal_ofReal (le_of_lt (chartDensity_pos _))]

end KnotHolonomy.Dots.Development.SphereIntegration
