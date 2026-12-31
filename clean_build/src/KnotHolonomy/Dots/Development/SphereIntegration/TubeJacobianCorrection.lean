import KnotHolonomy.Dots.Development.SphereIntegration.TubeLongitudinalJacobian

/-! The exact linear normal-frame correction in the actual Cartesian
Jacobian. Coefficients are defined by actual angular normal derivatives,
without an arclength or signed-curvature convention. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology Metric Module Manifold
open scoped InnerProductSpace Manifold ContDiff

namespace KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Family.KnotNormalFrame KnotHolonomy.Family.KnotNormalTwoFrame
open KnotHolonomy.Family.KnotTubeMap

/-- Literal tangent component of each actual angular normal-frame derivative. -/
def tubeNormalSpeedCoefficient (K : Representative) (s : Circle) (i : Fin 2) : ℝ :=
  ⟪unitTangent K s, tubeNormalAngularDerivative K s (EuclideanSpace.single i 1)⟫_ℝ

/-- The frame derivative is linear in the actual normal-plane coefficient. -/
theorem tubeNormalAngularDerivative_expand (K : Representative) (s : Circle) (v : E2) :
    tubeNormalAngularDerivative K s v =
      v 0 • tubeNormalAngularDerivative K s (EuclideanSpace.single 0 1) +
        v 1 • tubeNormalAngularDerivative K s (EuclideanSpace.single 1 1) := by
  have he : (fun t : ℝ => normalDirections K (s * Circle.exp t) v) =
      (fun t : ℝ => v 0 • normalDirections K (s * Circle.exp t) (EuclideanSpace.single 0 1) +
        v 1 • normalDirections K (s * Circle.exp t) (EuclideanSpace.single 1 1)) := by
    funext t
    simp [normalDirections_apply]
  have h := ((tubeNormalAngular_hasDerivAt K s (EuclideanSpace.single 0 1)).const_smul (v 0)).add
    ((tubeNormalAngular_hasDerivAt K s (EuclideanSpace.single 1 1)).const_smul (v 1))
  change deriv (fun t : ℝ => normalDirections K (s * Circle.exp t) v) 0 = _
  rw [he]
  exact h.deriv

theorem tubeLongitudinalCorrection_eq_sum (K : Representative) (s : Circle) (v : E2) :
    tubeLongitudinalCorrection K s v = ∑ i : Fin 2, tubeNormalSpeedCoefficient K s i * v i := by
  rw [tubeLongitudinalCorrection, tubeNormalAngularDerivative_expand]
  simp only [inner_add_right, real_inner_smul_right, Fin.sum_univ_two, tubeNormalSpeedCoefficient]
  ring

/-- Final exact Cartesian determinant magnitude: the true speed plus the
actual linear normal-frame correction, divided by the fourth power of sqrt(1+r²). -/
theorem actualTube_cartesian_absJacobian_coefficients (K : Representative) (s : Circle) (v : E2) :
    |(tubeAmbientRows (tubeOrientedVectors K s v (tubeAngularTangent K (s, v)))).det| =
      |tubeLongitudinalSpeed K s + ∑ i : Fin 2, tubeNormalSpeedCoefficient K s i * v i| /
        (1 + ‖v‖ ^ 2) ^ 2 := by
  rw [actualTube_cartesian_absJacobian, tubeLongitudinalCorrection_eq_sum]

end KnotHolonomy.Dots.Development.SphereIntegration
