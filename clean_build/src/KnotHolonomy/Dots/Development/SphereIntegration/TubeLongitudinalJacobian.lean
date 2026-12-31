import KnotHolonomy.Dots.Development.SphereIntegration.TubeCartesianJacobian

/-! The actual longitudinal frame correction and exact signed Cartesian
volume-frame determinant. Measure change of variables remains separate. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology Metric Module Manifold
open scoped InnerProductSpace Manifold ContDiff

namespace KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Family.KnotNormalFrame KnotHolonomy.Family.KnotNormalTwoFrame
open KnotHolonomy.Family.KnotNormalOrientation KnotHolonomy.Family.KnotTubeMap
open KnotHolonomy.Unknotting.DiagramEquivalence

/-- Actual angular derivative of the already fixed normal frame applied to v. -/
def tubeNormalAngularDerivative (K : Representative) (s : Circle) (v : E2) : E4 :=
  deriv (fun t : ℝ => normalDirections K (s * Circle.exp t) v) 0

theorem tubeNormalAngular_hasDerivAt (K : Representative) (s : Circle) (v : E2) :
    HasDerivAt (fun t : ℝ => normalDirections K (s * Circle.exp t) v)
      (tubeNormalAngularDerivative K s v) 0 :=
  (((normalDirections_contMDiff K).comp
    ((DiagramReparametrization.angularCurve_contMDiff s).prodMk contMDiff_const)).contDiff.differentiable
      (by simp) 0).hasDerivAt

/-- Longitudinal differentiation includes the actual varying normal frame. -/
theorem tubeAngularTangent_formula (K : Representative) (s : Circle) (v : E2) :
    tubeAngularTangent K (s, v) = scale v •
      (KnotHolonomy.Family.KnotNormalFrame.angularTangent K s + tubeNormalAngularDerivative K s v) := by
  have hp : HasDerivAt (fun t : ℝ => ambientPosition K (s * Circle.exp t))
      (KnotHolonomy.Family.KnotNormalFrame.angularTangent K s) 0 :=
    (((ambientPosition_contMDiff K).comp
      (DiagramReparametrization.angularCurve_contMDiff s)).contDiff.differentiable (by simp) 0).hasDerivAt
  have h := (hp.add (tubeNormalAngular_hasDerivAt K s v)).const_smul (scale v)
  exact h.deriv

/-- The true longitudinal speed correction, with no arclength or curvature
sign convention imposed. -/
def tubeLongitudinalCorrection (K : Representative) (s : Circle) (v : E2) : ℝ :=
  ⟪unitTangent K s, tubeNormalAngularDerivative K s v⟫_ℝ

theorem tubeAngularTangent_unit_component (K : Representative) (s : Circle) (v : E2) :
    ⟪unitTangent K s, tubeAngularTangent K (s, v)⟫_ℝ =
      scale v * (tubeLongitudinalSpeed K s + tubeLongitudinalCorrection K s v) := by
  rw [tubeAngularTangent_formula, real_inner_smul_right, inner_add_right,
    angularTangent_eq_norm_smul_unitTangent, real_inner_smul_right, unitTangent_inner_self, mul_one]
  rfl

/-- Signed outward-first actual tube-frame determinant. The +1 ambient knot
frame orientation is retained; normal-connection terms cancel in the determinant. -/
theorem actualTube_cartesian_signedJacobian (K : Representative) (s : Circle) (v : E2) :
    (tubeAmbientRows (tubeOrientedVectors K s v (tubeAngularTangent K (s, v)))).det =
      scale v ^ 4 * (tubeLongitudinalSpeed K s + tubeLongitudinalCorrection K s v) := by
  rw [tubeOrientedVectors_det, tubeAngularTangent_unit_component]
  ring

theorem tubeScale_fourth (v : E2) : scale v ^ 4 = ((1 + ‖v‖ ^ 2) ^ 2)⁻¹ := by
  have hd : denominator v ^ 2 = 1 + ‖v‖ ^ 2 := Real.sq_sqrt (by positivity)
  rw [scale, inv_pow, show (4 : ℕ) = 2 * 2 from rfl, pow_mul, hd]

/-- Absolute Cartesian frame Jacobian, with actual speed and frame correction.
This is a proved determinant formula, not yet a pullback-measure theorem. -/
theorem actualTube_cartesian_absJacobian (K : Representative) (s : Circle) (v : E2) :
    |(tubeAmbientRows (tubeOrientedVectors K s v (tubeAngularTangent K (s, v)))).det| =
      |tubeLongitudinalSpeed K s + tubeLongitudinalCorrection K s v| / (1 + ‖v‖ ^ 2) ^ 2 := by
  rw [actualTube_cartesian_signedJacobian, tubeScale_fourth, abs_mul, abs_inv,
    abs_of_pos (by positivity : 0 < (1 + ‖v‖ ^ 2) ^ 2)]
  ring

end KnotHolonomy.Dots.Development.SphereIntegration
