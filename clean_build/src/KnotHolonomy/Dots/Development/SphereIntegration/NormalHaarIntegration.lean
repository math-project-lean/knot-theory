import KnotHolonomy.Dots.Development.SphereIntegration.NormalPolarMeasure

/-! The exact Euclidean normal-ball measure in positive radius and normalized
meridional Haar coordinates, including the actual factor 2pi*r. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology Metric Module Manifold MeasureTheory
open scoped InnerProductSpace Manifold ContDiff ENNReal

namespace KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Family.KnotNormalTwoFrame KnotHolonomy.Family.KnotBoundaryTorus

local instance : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

/-- Exact angular interval-to-Haar conversion at each fixed radius. -/
theorem normal_polar_angular_lintegral (r : ℝ) (F : E2 → ENNReal) :
    (∫⁻ theta in Ioo (-Real.pi) Real.pi, ENNReal.ofReal r * F (normalPolarMap (r, theta))) =
      ENNReal.ofReal (2 * Real.pi) * (ENNReal.ofReal r *
        ∫⁻ z : TubeAngle, F (r • circleCoordinates (AddCircle.homeomorphCircle' z)) ∂AddCircle.haarAddCircle) := by
  have h := AddCircle.lintegral_preimage (2 * Real.pi) (-Real.pi)
    (fun z : TubeAngle => F (r • circleCoordinates (AddCircle.homeomorphCircle' z)))
  rw [show -Real.pi + 2 * Real.pi = Real.pi by ring,
    tubeAngle_volume_eq_haar, lintegral_smul_measure] at h
  have hh : (∫⁻ theta in Ioc (-Real.pi) Real.pi, F (normalPolarMap (r, theta))) =
      ENNReal.ofReal (2 * Real.pi) *
        ∫⁻ z : TubeAngle, F (r • circleCoordinates (AddCircle.homeomorphCircle' z)) ∂AddCircle.haarAddCircle := by
    simpa only [normalPolarMap, tubeAngle_homeomorphCircle_mk, smul_eq_mul] using h
  rw [Measure.restrict_congr_set (Ioo_ae_eq_Ioc : Ioo (-Real.pi) Real.pi =ᵐ[(volume : Measure ℝ)]
    Ioc (-Real.pi) Real.pi),
    lintegral_const_mul' (ENNReal.ofReal r) _ ENNReal.ofReal_ne_top, hh]
  ac_rfl

/-- The original Euclidean normal-volume integral equals the normalized
meridian/radius integral with its proved 2pi*r density. -/
theorem normal_ball_lintegral_haar (R : ℝ) (F : E2 → ENNReal) (hF : Measurable F) :
    (∫⁻ v in Metric.ball (0 : E2) R, F v) =
      ENNReal.ofReal (2 * Real.pi) * ∫⁻ r in Ioo (0 : ℝ) R, ENNReal.ofReal r *
        (∫⁻ z : TubeAngle, F (r • circleCoordinates (AddCircle.homeomorphCircle' z)) ∂AddCircle.haarAddCircle) := by
  rw [normal_ball_lintegral_polar R F hF]
  simp_rw [normal_polar_angular_lintegral]
  rw [lintegral_const_mul' (ENNReal.ofReal (2 * Real.pi)) _ ENNReal.ofReal_ne_top]

end KnotHolonomy.Dots.Development.SphereIntegration
