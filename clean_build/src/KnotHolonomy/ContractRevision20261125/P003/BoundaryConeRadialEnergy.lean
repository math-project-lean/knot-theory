import KnotHolonomy.ContractRevision20261125.P003.BoundaryConeRadialSegments

/-! Exact energy of the original target-coordinate radial path. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open Set Function Manifold Bundle
open scoped Topology Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261125.P003.BoundaryConeRadialEnergy
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013.ASDGeometry
open BoundaryConeRadialRigidity BoundaryConeRadiusCalculus BoundaryConeRadialSegments

theorem normalRadius_sq (z : Model 4) : normalRadius z ^ 2 = z 2 ^ 2 + z 3 ^ 2 :=
  Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))

@[simp] theorem normalVector_two (z : Model 4) : normalVector z 2 = z 2 := rfl
@[simp] theorem normalVector_three (z : Model 4) : normalVector z 3 = z 3 := rfl

@[simp] theorem radialSegment_two (z : Model 4) (r : ℝ) :
    radialSegment z r 2 = r * z 2 := by
  simp [radialSegment, axisPoint, normalVector]

@[simp] theorem radialSegment_three (z : Model 4) (r : ℝ) :
    radialSegment z r 3 = r * z 3 := by
  simp [radialSegment, axisPoint, normalVector]

theorem normalRadius_radialSegment (z : Model 4) {r : ℝ} (hr : 0 ≤ r) :
    normalRadius (radialSegment z r) = r * normalRadius z := by
  unfold normalRadius
  have h : (radialSegment z r 2)^2 + (radialSegment z r 3)^2 =
      r^2 * (z 2 ^ 2 + z 3 ^ 2) := by
    simp only [radialSegment_two, radialSegment_three]
    ring
  rw [h, Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr]

theorem radialSegment_offAxis {z : Model 4} {r : ℝ} (hr : r ≠ 0)
    (hz : ¬ (z 2 = 0 ∧ z 3 = 0)) :
    ¬ (radialSegment z r 2 = 0 ∧ radialSegment z r 3 = 0) := by
  simpa only [radialSegment_two, radialSegment_three, mul_eq_zero, hr, false_or] using hz

@[simp] theorem baseCoordinates_normalVector (z : Model 4) :
    baseCoordinates (normalVector z) = 0 := by
  simp [baseCoordinates, normalVector]

@[simp] theorem angularCoefficient_radialSegment (z : Model 4) (r : ℝ) :
    angularCoefficient (radialSegment z r) (normalVector z) = 0 := by
  rw [angularCoefficient, radialSegment_two, radialSegment_three,
    normalVector_two, normalVector_three]
  have h : (r * z 2) * z 3 - (r * z 3) * z 2 = 0 := by ring
  rw [h, zero_div]

theorem radialCoefficient_radialSegment {z : Model 4}
    (hz : ¬ (z 2 = 0 ∧ z 3 = 0)) {r : ℝ} (hr : 0 < r) :
    radialCoefficient (radialSegment z r) (normalVector z) = normalRadius z := by
  rw [radialCoefficient, radialSegment_two, radialSegment_three,
    normalVector_two, normalVector_three]
  rw [normalRadius_radialSegment z hr.le]
  apply (div_eq_iff (mul_ne_zero hr.ne' (normalRadius_pos_of_offAxis hz).ne')).mpr
  calc
    (r * z 2) * z 2 + (r * z 3) * z 3 = r * (z 2 ^ 2 + z 3 ^ 2) := by ring
    _ = r * normalRadius z ^ 2 := by rw [normalRadius_sq]
    _ = normalRadius z * (r * normalRadius z) := by ring

theorem coneTensor_radialSegment (n : ℕ)
    (b : SmoothMetric (n := 2) (Model 2)) (a : Model 2 → Model 2 →L[ℝ] ℝ)
    {z : Model 4} (hz : ¬ (z 2 = 0 ∧ z 3 = 0)) {r : ℝ} (hr : 0 < r) :
    coneTensor n b a (radialSegment z r) (normalVector z) (normalVector z) =
      normalRadius z ^ 2 := by
  have hb : baseEnergy b (radialSegment z r) (normalVector z) = 0 :=
    (baseEnergy_eq_zero_iff b (radialSegment z r) (normalVector z)).mpr
      (baseCoordinates_normalVector z)
  rw [coneTensor_square_decomposition, hb, radialCoefficient_radialSegment hz hr,
    angularCoefficient_radialSegment, baseCoordinates_normalVector, map_zero]
  simp

end KnotHolonomy.ContractRevision20261125.P003.BoundaryConeRadialEnergy
