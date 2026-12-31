import KnotHolonomy.Dots.Development.SphereIntegration.TubeConeIntegral

/-! Native sphere integration over the actual tube ball is reduced to the
proved actual radial-cone change of variables. This is a nonnegative integral
identity, not a totalized Bochner finiteness assertion. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function MeasureTheory Metric
open scoped ENNReal Pointwise

namespace KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Family.KnotTubularNeighborhood

/-- Exact radial-sector expression for the existing native sphere measure,
restricted to the actual tube image. -/
theorem toSphere_lintegral_tubeCone (K : Representative) {R : ℝ} (hR : R ≤ tubeRadius K)
    (f : S3 → ENNReal) (hf : Measurable f) :
    (∫⁻ p in tubeBallImage K R, f p ∂(volume : Measure E4).toSphere) =
      (4 : ENNReal) * ∫⁻ z in tubeCone K '' tubeConeSlab R, f (radialDirection z) := by
  have hs := (tubeBallImage_isOpen K hR).measurableSet
  have hp := radialDirection_measurable hs
  rw [← lintegral_indicator hs, ← sphereSurfaceMeasure_eq_toSphere, sphereSurfaceMeasure,
    lintegral_smul_measure, lintegral_map (hf.indicator hs) radialDirection_measurable]
  change (4 : ENNReal) * (∫⁻ z in Metric.ball (0 : E4) 1,
    (tubeBallImage K R).indicator f (radialDirection z)) = _
  have he : (fun z : E4 => (tubeBallImage K R).indicator f (radialDirection z)) =
      (radialDirection ⁻¹' tubeBallImage K R).indicator (fun z => f (radialDirection z)) := by
    funext z
    rfl
  rw [he, lintegral_indicator hp, Measure.restrict_restrict hp,
    Measure.restrict_congr_set (tubeCone_image_ae_sector K R).symm]

/-- The true native tube integral, already with its exact computed Jacobian,
prior to the independent radius/angle/normal Tonelli split. -/
theorem toSphere_lintegral_tubeCone_coordinates (K : Representative) {R : ℝ} (hR : R ≤ tubeRadius K)
    (f : S3 → ENNReal) (hf : Measurable f) :
    (∫⁻ p in tubeBallImage K R, f p ∂(volume : Measure E4).toSphere) =
      (4 : ENNReal) * ∫⁻ y in tubeConeSlab R, ENNReal.ofReal (|y 0| ^ 3) *
        (ENNReal.ofReal (tubeCartesianJacobian K (Circle.exp (y 1), tubeNormalCoordinates y)) *
          f (KnotHolonomy.Family.KnotTubeMap.tubeMap K (Circle.exp (y 1), tubeNormalCoordinates y))) := by
  rw [toSphere_lintegral_tubeCone K hR f hf,
    lintegral_tubeCone_image K hR (fun z : E4 => f (radialDirection z))
      (hf.comp radialDirection_measurable)]
  congr 1
  apply setLIntegral_congr_fun (tubeConeSlab_measurableSet R)
  intro y hy
  dsimp only
  rw [radialDirection_tubeCone K y hy.1.1, mul_assoc]

end KnotHolonomy.Dots.Development.SphereIntegration
