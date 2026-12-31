import KnotHolonomy.Dots.Development.SphereIntegration.RadialMeasure
import Mathlib.Dynamics.Ergodic.MeasurePreserving

/-! Orthogonal invariance of the constructed actual sphere measure, proved from
actual ambient Lebesgue invariance and radial normalization away from zero. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function MeasureTheory Metric
open scoped ENNReal

namespace KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Unknotting.KnotType

/-- Actual radial normalization commutes with an actual ambient orthogonal map,
away from the single totalized input zero. -/
theorem radialDirection_orthogonal (e : E4 ≃ₗᵢ[ℝ] E4) {x : E4} (hx : x ≠ 0) :
    radialDirection (e x) = e.unitSphereIsometryEquiv (radialDirection x) := by
  have hex : e x ≠ 0 := by
    intro h
    apply hx
    apply e.injective
    simpa only [map_zero] using h
  apply Subtype.ext
  rw [radialDirection_coe_of_ne_zero hex, LinearIsometryEquiv.coe_unitSphereIsometryEquiv_apply,
    radialDirection_coe_of_ne_zero hx, e.norm_map, map_smul]

/-- Restricting the actual ambient invariant volume to its invariant unit ball
retains the exact measure-preserving identity. -/
theorem unitBallVolume_map_orthogonal (e : E4 ≃ₗᵢ[ℝ] E4) :
    Measure.map e unitBallVolume = unitBallVolume := by
  have hpre : e ⁻¹' Metric.ball (0 : E4) 1 = Metric.ball (0 : E4) 1 := by
    ext x
    simp only [mem_preimage, Metric.mem_ball, dist_zero_right, e.norm_map]
  have h := e.measurePreserving.restrict_preimage (s := Metric.ball (0 : E4) 1)
    isOpen_ball.measurableSet
  rw [hpre] at h
  exact h.map_eq

/-- The constructed radius-one surface measure is invariant under the existing
actual sphere isometry induced by every ambient orthogonal equivalence. -/
theorem sphereSurfaceMeasure_map_orthogonal (e : E4 ≃ₗᵢ[ℝ] E4) :
    Measure.map e.unitSphereIsometryEquiv sphereSurfaceMeasure = sphereSurfaceMeasure := by
  have he : Measurable e.unitSphereIsometryEquiv := e.unitSphereIsometryEquiv.continuous.measurable
  have hn : ∀ᵐ x ∂unitBallVolume, x ≠ 0 := by
    change ∀ᵐ x ∂(volume : Measure E4).restrict (Metric.ball 0 1), x ≠ 0
    exact ae_restrict_of_ae ((volume : Measure E4).ae_ne 0)
  rw [sphereSurfaceMeasure, Measure.map_smul _ he.aemeasurable,
    Measure.map_map he radialDirection_measurable]
  congr 1
  calc
    Measure.map (e.unitSphereIsometryEquiv ∘ radialDirection) unitBallVolume =
        Measure.map (radialDirection ∘ e) unitBallVolume := by
      apply Measure.map_congr
      filter_upwards [hn] with x hx
      exact (radialDirection_orthogonal e hx).symm
    _ = Measure.map radialDirection (Measure.map e unitBallVolume) :=
      (Measure.map_map radialDirection_measurable e.continuous.measurable).symm
    _ = Measure.map radialDirection unitBallVolume := by rw [unitBallVolume_map_orthogonal]

end KnotHolonomy.Dots.Development.SphereIntegration
