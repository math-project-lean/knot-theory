import KnotHolonomy.Dots.Development.SphereIntegration.NativeMeasure
import KnotHolonomy.Dots.Development.SphereIntegration.Normalization
import KnotHolonomy.Dots.Development.SphereIntegration.OrthogonalInvariance

/-! Concrete properties stated directly for the pinned native sphere measure.
All inherit the actual ambient E4 volume convention through the proved equality. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function MeasureTheory Metric
open scoped ENNReal

namespace KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Unknotting.KnotType

theorem toSphere_total :
    (volume : Measure E4).toSphere univ = ENNReal.ofReal (2 * Real.pi ^ 2) := by
  rw [← sphereSurfaceMeasure_eq_toSphere]
  exact sphereSurfaceMeasure_total

theorem toSphere_singleton (p : S3) : (volume : Measure E4).toSphere {p} = 0 := by
  rw [← sphereSurfaceMeasure_eq_toSphere]
  exact sphereSurfaceMeasure_singleton p

theorem toSphere_map_orthogonal (e : E4 ≃ₗᵢ[ℝ] E4) :
    Measure.map e.unitSphereIsometryEquiv (volume : Measure E4).toSphere =
      (volume : Measure E4).toSphere := by
  rw [← sphereSurfaceMeasure_eq_toSphere]
  exact sphereSurfaceMeasure_map_orthogonal e

/-- Orthogonal invariance of the actual positive measure; determinant signs
will be retained separately for integration of oriented differential forms. -/
theorem toSphere_measurePreserving_orthogonal (e : E4 ≃ₗᵢ[ℝ] E4) :
    MeasurePreserving e.unitSphereIsometryEquiv
      (volume : Measure E4).toSphere (volume : Measure E4).toSphere :=
  ⟨e.unitSphereIsometryEquiv.continuous.measurable, toSphere_map_orthogonal e⟩

end KnotHolonomy.Dots.Development.SphereIntegration
