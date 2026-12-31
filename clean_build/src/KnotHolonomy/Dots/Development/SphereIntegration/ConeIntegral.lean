import KnotHolonomy.Dots.Development.SphereIntegration.RadialJacobian
import KnotHolonomy.Dots.Development.SphereIntegration.RadialFubini
import Mathlib.MeasureTheory.Function.Jacobian

/-! Genuine Euclidean change of variables for the constructed radial chart.
The target E4-to-coordinate conversion is the explicit volume-preserving map,
and the omitted actual radial fiber is removed using its proved zero volume. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function MeasureTheory Metric
open scoped ENNReal ContDiff

namespace KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Geometry

/-- The literal positive density determined by the actual outward-first derivative frame. -/
def chartDensity (x : R3) : ℝ := (4 / (OrientedSphereChart.squaredRadius x + 4)) ^ 3

theorem chartDensity_pos (x : R3) : 0 < chartDensity x :=
  pow_pos (div_pos (by norm_num) (OrientedSphereChart.denominator_pos x)) 3

theorem chartDensity_continuous : Continuous chartDensity := by
  have hq : Continuous (fun x : R3 => OrientedSphereChart.squaredRadius x + 4) := by
    unfold OrientedSphereChart.squaredRadius
    fun_prop
  exact (continuous_const.div hq (fun x => (OrientedSphereChart.denominator_pos x).ne')).pow 3

theorem radialCone_image_ae_unitBall :
    radialCone '' radialSlab =ᵐ[(volume : Measure E4)] Metric.ball 0 1 := by
  apply ae_eq_set.mpr
  refine ⟨?_, unitBall_diff_radialCone_volume_zero⟩
  have hs : radialCone '' radialSlab ⊆ Metric.ball (0 : E4) 1 := by
    rw [radialCone_image_slab]
    intro z hz
    simpa only [Metric.mem_ball, dist_zero_right] using hz.2.1
  rw [sdiff_eq_empty.mpr hs, measure_empty]

/-- The exact actual radial change-of-variables formula for any measurable
nonnegative ambient integrand. No integrability or desired density is assumed. -/
theorem lintegral_unitBall_radialCone (f : E4 → ENNReal) (hf : Measurable f) :
    (∫⁻ z in Metric.ball (0 : E4) 1, f z) =
      ∫⁻ y in radialSlab, ENNReal.ofReal (|radialPart y| ^ 3) *
        ENNReal.ofReal (chartDensity (angularPart y)) * f (radialCone y) := by
  have hi : InjOn radialConeCoordinates radialSlab := by
    intro x hx y hy h
    apply radialCone_injOn_positive hx.1 hy.1
    exact ambientCoordinates.injective h
  have hd : ∀ y ∈ radialSlab,
      HasFDerivWithinAt radialConeCoordinates (radialCoordinateDerivative y) radialSlab y :=
    fun y _ => (radialConeCoordinates_hasFDerivAt y).hasFDerivWithinAt
  have hm := measurable_image_of_fderivWithin radialSlab_measurableSet hd hi
  have hp : ambientCoordinates ⁻¹' (radialConeCoordinates '' radialSlab) = radialCone '' radialSlab := by
    change ambientCoordinates ⁻¹' ((ambientCoordinates ∘ radialCone) '' radialSlab) = _
    rw [Set.image_comp, Set.preimage_image_eq _ ambientCoordinates.injective]
  have hv := ambientCoordinates_measurePreserving.setLIntegral_comp_preimage hm
    (hf.comp ambientCoordinates.symm.continuous.measurable)
  have hc := lintegral_image_eq_lintegral_abs_det_fderiv_mul (volume : Measure R4)
    radialSlab_measurableSet hd hi (fun z : R4 => f (ambientCoordinates.symm z))
  calc
    (∫⁻ z in Metric.ball (0 : E4) 1, f z) = ∫⁻ z in radialCone '' radialSlab, f z :=
      by rw [Measure.restrict_congr_set radialCone_image_ae_unitBall.symm]
    _ = ∫⁻ z in radialConeCoordinates '' radialSlab, f (ambientCoordinates.symm z) := by
      simpa only [hp, Function.comp_apply, ContinuousLinearEquiv.symm_apply_apply] using hv
    _ = ∫⁻ y in radialSlab, ENNReal.ofReal |(radialCoordinateDerivative y).det| *
          f (ambientCoordinates.symm (radialConeCoordinates y)) := hc
    _ = _ := by
      apply setLIntegral_congr_fun radialSlab_measurableSet
      intro y hy
      have hdet : (radialCoordinateDerivative y).det =
          radialPart y ^ 3 * chartDensity (angularPart y) := by
        rw [← (radialConeCoordinates_hasFDerivAt y).fderiv]
        exact radialConeCoordinates_fderiv_det y
      have hpos : 0 < radialPart y ^ 3 * chartDensity (angularPart y) :=
        mul_pos (pow_pos hy.1 3) (chartDensity_pos _)
      dsimp only
      rw [hdet, abs_of_pos hpos, ENNReal.ofReal_mul (le_of_lt (pow_pos hy.1 3)),
        abs_of_pos hy.1]
      simp only [radialConeCoordinates, ContinuousLinearEquiv.symm_apply_apply]

end KnotHolonomy.Dots.Development.SphereIntegration
