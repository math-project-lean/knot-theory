import KnotHolonomy.ContractRevision20261025.NativeNormalAngularCartan

/-!
Uniform estimates for the NORMAL part of the literal original coneTensor.
The base metric, original normal radius, cone integer, and actual supplied
normal connection are unchanged. The estimates use only the two real normal
coordinates and Cauchy's inequality. No normal frame, transition law, desired
jet vanishing, curvature, or integrability is an assumption.

These are estimates needed before the first base-normal jet of an actual
metric-preserving chart transition can be separated at the axis. They do not
assert either the first or second jet vanishes. In particular no angle limit
or previously established orthogonality is needed for this uniform bound.

Uncompiled source draft. No native execution or qualification is claimed.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000
open Set Function Manifold
open scoped Topology ContDiff Manifold

namespace KnotHolonomy.ContractRevision20261025.NativeConeMetricNormalBounds
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013.ASDGeometry
open KnotHolonomy.ContractRevision20261025.NativeNormalAngularCartan

theorem normalRadius_nonneg (z : Model 4) : 0 ≤ normalRadius z :=
  Real.sqrt_nonneg _

theorem normalRadius_sq (z : Model 4) :
    (normalRadius z)^2 = (z 2)^2 + (z 3)^2 :=
  Real.sq_sqrt (add_nonneg (sq_nonneg (z 2)) (sq_nonneg (z 3)))

/-- Cauchy's inequality in exactly the two original normal coordinates. -/
theorem normalDot_abs_le (z v : Model 4) :
    |z 2 * v 2 + z 3 * v 3| ≤ normalRadius z * normalRadius v := by
  apply (sq_le_sq₀ (abs_nonneg _)
    (mul_nonneg (normalRadius_nonneg z) (normalRadius_nonneg v))).mp
  rw [sq_abs,mul_pow,normalRadius_sq z,normalRadius_sq v]
  nlinarith [sq_nonneg (z 2 * v 3 - z 3 * v 2)]

/-- The same bound for the original positively oriented normal determinant. -/
theorem normalDet_abs_le (z v : Model 4) :
    |z 2 * v 3 - z 3 * v 2| ≤ normalRadius z * normalRadius v := by
  apply (sq_le_sq₀ (abs_nonneg _)
    (mul_nonneg (normalRadius_nonneg z) (normalRadius_nonneg v))).mp
  rw [sq_abs,mul_pow,normalRadius_sq z,normalRadius_sq v]
  nlinarith [sq_nonneg (z 2 * v 2 + z 3 * v 3)]

/-- The actual radial coefficient is bounded uniformly in the approaching
normal angle. normalRadius v is just the length of v's normal components. -/
theorem radialCoefficient_abs_le (z v : Model 4)
    (hz : ¬ (z 2 = 0 ∧ z 3 = 0)) :
    |radialCoefficient z v| ≤ normalRadius v := by
  have hr := normal_radius_pos z hz
  change |(z 2 * v 2 + z 3 * v 3) / normalRadius z| ≤ normalRadius v
  rw [abs_div,abs_of_pos hr]
  apply (div_le_iff₀ hr).mpr
  simpa only [mul_comm] using normalDot_abs_le z v

/-- Multiplication by the original geodesic normal radius removes the
actual angular coefficient's 1/r size. No angle convergence is assumed. -/
theorem scaledAngularCoefficient_abs_le (z v : Model 4)
    (hz : ¬ (z 2 = 0 ∧ z 3 = 0)) :
    |normalRadius z * angularCoefficient z v| ≤ normalRadius v := by
  have hr := normal_radius_pos z hz
  have he : normalRadius z * angularCoefficient z v =
      (z 2 * v 3 - z 3 * v 2) / normalRadius z := by
    change normalRadius z * ((z 2 * v 3 - z 3 * v 2) /
      ((z 2)^2 + (z 3)^2)) = _
    rw [← normalRadius_sq z]
    field_simp [hr.ne'] <;> ring
  rw [he,abs_div,abs_of_pos hr]
  apply (div_le_iff₀ hr).mpr
  simpa only [mul_comm] using normalDet_abs_le z v

/-- Include the SAME original normal connection coefficient without placing
any geometric condition on it or replacing it by a desired zero value. -/
theorem scaledConnectionAngular_abs_le
    (a : Model 2 → Model 2 →L[ℝ] ℝ) (z v : Model 4)
    (hz : ¬ (z 2 = 0 ∧ z 3 = 0)) :
    |normalRadius z * (angularCoefficient z v + a (baseCoordinates z) (baseCoordinates v))| ≤
      normalRadius v + normalRadius z * |a (baseCoordinates z) (baseCoordinates v)| := by
  calc
    |normalRadius z * (angularCoefficient z v + a (baseCoordinates z) (baseCoordinates v))| =
        |normalRadius z * angularCoefficient z v +
          normalRadius z * a (baseCoordinates z) (baseCoordinates v)| := by rw [mul_add]
    _ ≤ |normalRadius z * angularCoefficient z v| +
        |normalRadius z * a (baseCoordinates z) (baseCoordinates v)| := abs_add_le _ _
    _ ≤ normalRadius v + normalRadius z * |a (baseCoordinates z) (baseCoordinates v)| := by
      have ha : |normalRadius z * a (baseCoordinates z) (baseCoordinates v)| =
          normalRadius z * |a (baseCoordinates z) (baseCoordinates v)| := by
        rw [abs_mul,abs_of_nonneg (normalRadius_nonneg z)]
      rw [ha]
      exact add_le_add (scaledAngularCoefficient_abs_le z v hz) le_rfl

/-- Literally the first, base-metric term of the original coneTensor. -/
def coneBaseTensor (b : SmoothMetric (n := 2) (Model 2)) (z u v : Model 4) : ℝ :=
  b.tensor (baseCoordinates z)
    ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (baseCoordinates z)).symm (baseCoordinates u))
    ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (baseCoordinates z)).symm (baseCoordinates v))

/-- Uniform normal remainder estimate for the literal original cone metric.
The same squared cone denominator is retained. The theorem adds no smoothness,
frame, transition or integrability premise; its only point restriction is the
original off-axis condition. -/
theorem coneTensor_normal_remainder_abs_le (nu : ℕ)
    (b : SmoothMetric (n := 2) (Model 2))
    (a : Model 2 → Model 2 →L[ℝ] ℝ) (z u v : Model 4)
    (hz : ¬ (z 2 = 0 ∧ z 3 = 0)) :
    |coneTensor nu b a z u v - coneBaseTensor b z u v| ≤
      normalRadius u * normalRadius v +
        ((normalRadius u + normalRadius z * |a (baseCoordinates z) (baseCoordinates u)|) *
          (normalRadius v + normalRadius z * |a (baseCoordinates z) (baseCoordinates v)|)) /
            (nu : ℝ)^2 := by
  let A := normalRadius z *
    (angularCoefficient z u + a (baseCoordinates z) (baseCoordinates u))
  let B := normalRadius z *
    (angularCoefficient z v + a (baseCoordinates z) (baseCoordinates v))
  let U := normalRadius u + normalRadius z * |a (baseCoordinates z) (baseCoordinates u)|
  let V := normalRadius v + normalRadius z * |a (baseCoordinates z) (baseCoordinates v)|
  have hA : |A| ≤ U := scaledConnectionAngular_abs_le a z u hz
  have hB : |B| ≤ V := scaledConnectionAngular_abs_le a z v hz
  have hU : 0 ≤ U := add_nonneg (normalRadius_nonneg u)
    (mul_nonneg (normalRadius_nonneg z) (abs_nonneg _))
  have he : coneTensor nu b a z u v - coneBaseTensor b z u v =
      radialCoefficient z u * radialCoefficient z v + (A * B) / (nu : ℝ)^2 := by
    change (coneBaseTensor b z u v + radialCoefficient z u * radialCoefficient z v +
      (normalRadius z)^2 / (nu : ℝ)^2 *
        (angularCoefficient z u + a (baseCoordinates z) (baseCoordinates u)) *
        (angularCoefficient z v + a (baseCoordinates z) (baseCoordinates v))) -
      coneBaseTensor b z u v = _
    dsimp only [A,B]
    ring
  rw [he]
  calc
    |radialCoefficient z u * radialCoefficient z v + (A * B) / (nu : ℝ)^2| ≤
        |radialCoefficient z u * radialCoefficient z v| + |(A * B) / (nu : ℝ)^2| :=
      abs_add_le _ _
    _ = |radialCoefficient z u| * |radialCoefficient z v| +
        (|A| * |B|) / (nu : ℝ)^2 := by
      rw [abs_mul,abs_div,abs_mul,abs_of_nonneg (sq_nonneg (nu : ℝ))]
    _ ≤ normalRadius u * normalRadius v + (U * V) / (nu : ℝ)^2 := by
      exact add_le_add
        (mul_le_mul (radialCoefficient_abs_le z u hz) (radialCoefficient_abs_le z v hz)
          (abs_nonneg _) (normalRadius_nonneg u))
        (div_le_div_of_nonneg_right (mul_le_mul hA hB (abs_nonneg B) hU)
          (sq_nonneg (nu : ℝ)))

end KnotHolonomy.ContractRevision20261025.NativeConeMetricNormalBounds
