import KnotHolonomy.Dots.Development.SphereIntegration.TubePolarAlgebra
import KnotHolonomy.Dots.Development.ImmersedCobordism.BoundaryOrientation

/-! The actual polar radial and angular derivatives and their exact r
Jacobian factor. No native volume or Haar conversion is assumed. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology Metric Module Manifold
open scoped InnerProductSpace Manifold ContDiff Matrix

namespace KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Family.KnotNormalFrame KnotHolonomy.Family.KnotNormalTwoFrame
open KnotHolonomy.Family.KnotBoundaryTorus KnotHolonomy.Family.KnotTubeMap
open KnotHolonomy.Dots.Development.ImmersedCobordism

/-- Literal polar normal coordinates in the unchanged actual tube. -/
def tubePolarAmbient (K : Representative) (s : Circle) (r theta : ℝ) : E4 :=
  ambientTube K (s, r • circleCoordinates (Circle.exp theta))

theorem tubePolar_radial_hasDerivAt (K : Representative) (s : Circle) (r theta : ℝ) :
    HasDerivAt (fun t : ℝ => tubePolarAmbient K s t theta)
      (tubeFiberDerivative K s (r • circleCoordinates (Circle.exp theta))
        (circleCoordinates (Circle.exp theta))) r := by
  exact (ambientTube_hasFDerivAt_fiber K s _).comp_hasDerivAt r
    (by
      convert (hasDerivAt_id r).smul_const (circleCoordinates (Circle.exp theta)) using 1 <;>
        first | rfl | simp)

theorem tubePolar_angular_hasDerivAt (K : Representative) (s : Circle) (r theta : ℝ) :
    HasDerivAt (fun t : ℝ => tubePolarAmbient K s r t)
      (tubeFiberDerivative K s (r • circleCoordinates (Circle.exp theta))
        (r • sourceAngularVelocity theta)) theta := by
  exact (ambientTube_hasFDerivAt_fiber K s _).comp_hasDerivAt theta
    ((circlePoint_exp_hasDerivAt theta).const_smul r)

/-- The exact source polar determinant is r, for the actual positive angular
Circle parameterization used in the fixed normal plane. -/
theorem tubePolar_source_det (r theta : ℝ) :
    circleCoordinates (Circle.exp theta) 0 * (r • sourceAngularVelocity theta) 1 -
      circleCoordinates (Circle.exp theta) 1 * (r • sourceAngularVelocity theta) 0 = r := by
  simpa only [sourceFrameDet, Matrix.det_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    mul_comm] using source_radial_angular_det r theta

/-- Outward-first actual polar frame, with both polar vectors given by the
literal derivatives of the actual polar ambient tube map. -/
def tubePolarVectors (K : Representative) (s : Circle) (r theta : ℝ) : Fin 4 → E4 :=
  ![tubePolarAmbient K s r theta,
    tubeAngularTangent K (s, r • circleCoordinates (Circle.exp theta)),
    deriv (fun t : ℝ => tubePolarAmbient K s t theta) r,
    deriv (fun t : ℝ => tubePolarAmbient K s r t) theta]

/-- Signed polar determinant equals r times the proved signed Cartesian one. -/
theorem actualTube_polar_signedJacobian (K : Representative) (s : Circle) (r theta : ℝ) :
    (tubeAmbientRows (tubePolarVectors K s r theta)).det =
      r * scale (r • circleCoordinates (Circle.exp theta)) ^ 4 *
        (tubeLongitudinalSpeed K s + tubeLongitudinalCorrection K s
          (r • circleCoordinates (Circle.exp theta))) := by
  unfold tubePolarVectors
  rw [(tubePolar_radial_hasDerivAt K s r theta).deriv,
    (tubePolar_angular_hasDerivAt K s r theta).deriv, tubeAmbientRows_normal_change,
    tubePolar_source_det]
  change r * (tubeAmbientRows (tubeOrientedVectors K s
    (r • circleCoordinates (Circle.exp theta))
      (tubeAngularTangent K (s, r • circleCoordinates (Circle.exp theta))))).det = _
  rw [actualTube_cartesian_signedJacobian]
  ring

theorem tubePolar_normal_norm_sq (r theta : ℝ) :
    ‖r • circleCoordinates (Circle.exp theta)‖ ^ 2 = r ^ 2 := by
  rw [norm_smul, circleCoordinates_norm, mul_one, Real.norm_eq_abs, sq_abs]

/-- Absolute polar frame Jacobian on positive radii. The factor r is proved
from actual derivatives; conversion to normalized Haar measures is separate. -/
theorem actualTube_polar_absJacobian (K : Representative) (s : Circle) (r theta : ℝ)
    (hr : 0 ≤ r) :
    |(tubeAmbientRows (tubePolarVectors K s r theta)).det| =
      r * |tubeLongitudinalSpeed K s + ∑ i : Fin 2,
        tubeNormalSpeedCoefficient K s i * (r • circleCoordinates (Circle.exp theta)) i| /
          (1 + r ^ 2) ^ 2 := by
  rw [actualTube_polar_signedJacobian, tubeScale_fourth, tubePolar_normal_norm_sq,
    tubeLongitudinalCorrection_eq_sum, abs_mul, abs_mul, abs_of_nonneg hr,
    abs_inv, abs_of_pos (by positivity : 0 < (1 + r ^ 2) ^ 2)]
  ring

end KnotHolonomy.Dots.Development.SphereIntegration
