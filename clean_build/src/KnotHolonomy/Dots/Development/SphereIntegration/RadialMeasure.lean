import KnotHolonomy.Geometry.OrientedSphereChart
import KnotHolonomy.Unknotting.KnotType
import TauCeti.Geometry.Sphere.LinearIsometry
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Typeclasses.Finite

/-!
# Actual radial-cone surface measure on the fixed unit three-sphere

The measure is constructed from actual four-dimensional Lebesgue volume,
restricted to the actual unit ball, by radial normalization and multiplication
by four. No inherited ambient-subtype volume is used as surface volume.
The oriented-chart density and its geometric identification are separate
proofs built on this concrete definition.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function MeasureTheory Metric
open scoped ENNReal

namespace KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Unknotting.KnotType

abbrev E4 := EuclideanSpace ℝ (Fin 4)

/-- Radial normalization into the existing actual sphere. Only the null input
zero is totalized using the already existing north pole. -/
def radialDirection (x : E4) : S3 := by
  classical
  exact ⟨if x = 0 then (KnotHolonomy.Unknotting.SphereChart.northPole : E4)
    else ‖x‖⁻¹ • x, by
      split_ifs with hx
      · exact KnotHolonomy.Unknotting.SphereChart.northPole.property
      · simp only [Metric.mem_sphere, dist_zero_right, norm_smul, norm_inv,
          Real.norm_of_nonneg (norm_nonneg x)]
        exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)⟩

@[simp] theorem radialDirection_coe_of_ne_zero {x : E4} (hx : x ≠ 0) :
    (radialDirection x : E4) = ‖x‖⁻¹ • x := by
  simp only [radialDirection, hx, ↓reduceIte]

@[simp] theorem radialDirection_zero :
    radialDirection 0 = KnotHolonomy.Unknotting.SphereChart.northPole := by
  apply Subtype.ext
  simp [radialDirection]

/-- The actual radial map is measurable despite its harmless value at zero. -/
theorem radialDirection_measurable : Measurable radialDirection := by
  classical
  exact (Measurable.ite (measurableSet_singleton (0 : E4)) measurable_const
    (measurable_norm.inv.smul measurable_id)).subtype_mk

/-- Actual ambient volume restricted to the open radius-one ball in E4. -/
def unitBallVolume : Measure E4 := volume.restrict (Metric.ball (0 : E4) 1)

instance unitBallVolume_isFinite : IsFiniteMeasure unitBallVolume where
  measure_univ_lt_top := by
    simpa only [unitBallVolume, Measure.restrict_apply MeasurableSet.univ,
      univ_inter] using (Metric.isBounded_ball (x := (0 : E4)) (r := 1)).measure_lt_top

/-- The constructed radius-one sphere surface measure is four times actual
ambient radial-cone volume. No global MeasureSpace instance is replaced. -/
def sphereSurfaceMeasure : Measure S3 := (4 : NNReal) • Measure.map radialDirection unitBallVolume

instance sphereSurfaceMeasure_isFinite : IsFiniteMeasure sphereSurfaceMeasure := by
  unfold sphereSurfaceMeasure
  infer_instance

/-- The literal total-mass normalization, prior to evaluating the ambient ball volume. -/
theorem sphereSurfaceMeasure_univ : sphereSurfaceMeasure univ =
    4 * (volume : Measure E4) (Metric.ball (0 : E4) 1) := by
  rw [sphereSurfaceMeasure, Measure.smul_apply,
    Measure.map_apply radialDirection_measurable MeasurableSet.univ]
  simp [unitBallVolume]

end KnotHolonomy.Dots.Development.SphereIntegration
