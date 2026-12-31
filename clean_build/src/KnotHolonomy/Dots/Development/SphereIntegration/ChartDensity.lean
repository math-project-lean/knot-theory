import KnotHolonomy.Dots.Development.SphereIntegration.NativeMeasure
import KnotHolonomy.Dots.Development.SphereIntegration.ConeIntegral
import Mathlib.MeasureTheory.Measure.WithDensity

/-! The actual positive density of Mathlib's native sphere measure in the fixed
outward-oriented stereographic coordinates. The proof uses the computed radial
Jacobian, ambient change of variables, Tonelli, and the exact radial integral.
The equality is established for the existing native measure, not assumed as a
new sphere-volume definition. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function MeasureTheory Metric
open scoped ENNReal

namespace KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Geometry KnotHolonomy.Unknotting.KnotType

/-- Genuine chart-density formula for every measurable nonnegative integrand on
 the existing unit S3. This does not require integrability. -/
theorem toSphere_lintegral_orientedChart (f : S3 → ENNReal) (hf : Measurable f) :
    (∫⁻ p, f p ∂(volume : Measure E4).toSphere) =
      ∫⁻ x : R3, ENNReal.ofReal (chartDensity x) * f (OrientedSphereChart.chartMap x) := by
  have hm : Measurable (fun x : R3 =>
      ENNReal.ofReal (chartDensity x) * f (OrientedSphereChart.chartMap x)) :=
    chartDensity_continuous.measurable.ennreal_ofReal.mul
      (hf.comp OrientedSphereChart.chartMap_isEmbedding.continuous.measurable)
  have hc := lintegral_unitBall_radialCone (fun z => f (radialDirection z))
    (hf.comp radialDirection_measurable)
  have he : (∫⁻ y in radialSlab, ENNReal.ofReal (|radialPart y| ^ 3) *
        ENNReal.ofReal (chartDensity (angularPart y)) * f (radialDirection (radialCone y))) =
      ∫⁻ y in radialSlab, ENNReal.ofReal (|radialPart y| ^ 3) *
        (ENNReal.ofReal (chartDensity (angularPart y)) *
          f (OrientedSphereChart.chartMap (angularPart y))) := by
    apply setLIntegral_congr_fun radialSlab_measurableSet
    intro y hy
    dsimp only
    rw [radialDirection_radialCone y hy.1, mul_assoc]
  rw [he, radialSlab_lintegral_factor _ hm] at hc
  rw [← sphereSurfaceMeasure_eq_toSphere, sphereSurfaceMeasure,
    lintegral_smul_measure, lintegral_map hf radialDirection_measurable]
  change (4 : ENNReal) * (∫⁻ z in Metric.ball (0 : E4) 1, f (radialDirection z)) = _
  rw [hc, ← mul_assoc]
  rw [ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]

/-- The native surface measure equals the pushforward of the proved literal
chart density against the actual Pi-coordinate Lebesgue volume. -/
theorem toSphere_eq_map_orientedChart :
    (volume : Measure E4).toSphere = Measure.map OrientedSphereChart.chartMap
      ((volume : Measure R3).withDensity (fun x => ENNReal.ofReal (chartDensity x))) := by
  apply Measure.ext_of_lintegral
  intro f hf
  rw [lintegral_map hf OrientedSphereChart.chartMap_isEmbedding.continuous.measurable,
    lintegral_withDensity_eq_lintegral_mul (volume : Measure R3)
      (g := fun x => f (OrientedSphereChart.chartMap x))
      chartDensity_continuous.measurable.ennreal_ofReal
      (hf.comp OrientedSphereChart.chartMap_isEmbedding.continuous.measurable)]
  exact toSphere_lintegral_orientedChart f hf

end KnotHolonomy.Dots.Development.SphereIntegration
