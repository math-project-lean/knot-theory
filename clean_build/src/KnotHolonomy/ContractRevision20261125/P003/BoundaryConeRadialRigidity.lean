import KnotHolonomy.FullContracts20261013.ASDGeometry

/-!
Exact radial coercivity and its equality case for the original coneTensor.
The actual surface SmoothMetric and its normal connection are retained.
These algebraic statements do not assume or assert a coordinate rigidity
theorem, a smooth n-cover lift, or any connection regularity conclusion.
-/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
open Set Function Manifold Bundle
open scoped Topology Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261125.P003.BoundaryConeRadialRigidity
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013.ASDGeometry

/-- The original surface tensor evaluated on the actual Cartesian-to-tangent
identification appearing literally in coneTensor. -/
def baseEnergy (b : SmoothMetric (n := 2) (Model 2)) (z v : Model 4) : ℝ :=
  b.tensor (baseCoordinates z)
    ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (baseCoordinates z)).symm (baseCoordinates v))
    ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (baseCoordinates z)).symm (baseCoordinates v))

theorem baseEnergy_nonneg (b : SmoothMetric (n := 2) (Model 2)) (z v : Model 4) :
    0 ≤ baseEnergy b z v := by
  let w := (NormedSpace.fromTangentSpace (𝕜 := ℝ) (baseCoordinates z)).symm (baseCoordinates v)
  change 0 ≤ b.tensor (baseCoordinates z) w w
  by_cases hw : w = 0
  · simp only [hw, map_zero]
    exact le_rfl
  · exact (b.positive (baseCoordinates z) w hw).le

theorem baseEnergy_eq_zero_iff (b : SmoothMetric (n := 2) (Model 2)) (z v : Model 4) :
    baseEnergy b z v = 0 ↔ baseCoordinates v = 0 := by
  let w := (NormedSpace.fromTangentSpace (𝕜 := ℝ) (baseCoordinates z)).symm (baseCoordinates v)
  constructor
  · intro h
    have hw : w = 0 := by
      by_contra hw
      exact (ne_of_gt (b.positive (baseCoordinates z) w hw)) h
    have hi := congrArg (NormedSpace.fromTangentSpace (𝕜 := ℝ) (baseCoordinates z)) hw
    simpa only [w, ContinuousLinearEquiv.apply_symm_apply, map_zero] using hi
  · intro h
    simp only [baseEnergy, h, map_zero]

theorem coneTensor_square_decomposition (n : ℕ)
    (b : SmoothMetric (n := 2) (Model 2)) (a : Model 2 → Model 2 →L[ℝ] ℝ)
    (z v : Model 4) :
    coneTensor n b a z v v = baseEnergy b z v + radialCoefficient z v ^ 2 +
      (normalRadius z ^ 2 / (n : ℝ)^2) *
        (angularCoefficient z v + a (baseCoordinates z) (baseCoordinates v))^2 := by
  simp only [coneTensor, baseEnergy]
  ring

/-- This lower bound also holds at the axis and for the totalized n=0 value. -/
theorem radialCoefficient_sq_le (n : ℕ)
    (b : SmoothMetric (n := 2) (Model 2)) (a : Model 2 → Model 2 →L[ℝ] ℝ)
    (z v : Model 4) :
    radialCoefficient z v ^ 2 ≤ coneTensor n b a z v v := by
  rw [coneTensor_square_decomposition]
  have hb := baseEnergy_nonneg b z v
  have hq : 0 ≤ (normalRadius z ^ 2 / (n : ℝ)^2) *
      (angularCoefficient z v + a (baseCoordinates z) (baseCoordinates v))^2 :=
    mul_nonneg (div_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _)
  linarith

theorem normalRadius_pos_of_offAxis {z : Model 4}
    (hz : ¬ (z 2 = 0 ∧ z 3 = 0)) : 0 < normalRadius z := by
  apply Real.sqrt_pos.mpr
  by_cases h2 : z 2 = 0
  · have h3 : z 3 ≠ 0 := fun h3 => hz ⟨h2,h3⟩
    nlinarith [sq_pos_of_ne_zero h3]
  · nlinarith [sq_pos_of_ne_zero h2, sq_nonneg (z 3)]

/-- Equality removes the true surface tangent and the actual covariant
angular slot dtheta+a. The normal connection a is not set to zero. -/
theorem coneTensor_eq_radial_sq_iff (n : ℕ) (hn : n ≠ 0)
    (b : SmoothMetric (n := 2) (Model 2)) (a : Model 2 → Model 2 →L[ℝ] ℝ)
    {z : Model 4} (hz : 0 < normalRadius z) (v : Model 4) :
    coneTensor n b a z v v = radialCoefficient z v ^ 2 ↔
      baseCoordinates v = 0 ∧
      angularCoefficient z v + a (baseCoordinates z) (baseCoordinates v) = 0 := by
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  have hc : 0 < normalRadius z ^ 2 / (n : ℝ)^2 :=
    div_pos (sq_pos_of_pos hz) (sq_pos_of_ne_zero hnR)
  constructor
  · intro h
    rw [coneTensor_square_decomposition] at h
    have hb := baseEnergy_nonneg b z v
    have hq : 0 ≤ (normalRadius z ^ 2 / (n : ℝ)^2) *
        (angularCoefficient z v + a (baseCoordinates z) (baseCoordinates v))^2 :=
      mul_nonneg hc.le (sq_nonneg _)
    have hzero : baseEnergy b z v + (normalRadius z ^ 2 / (n : ℝ)^2) *
        (angularCoefficient z v + a (baseCoordinates z) (baseCoordinates v))^2 = 0 := by
      linarith
    have hp := (add_eq_zero_iff_of_nonneg hb hq).mp hzero
    refine ⟨(baseEnergy_eq_zero_iff b z v).mp hp.1, ?_⟩
    have hs := (mul_eq_zero.mp hp.2).resolve_left hc.ne'
    exact (sq_eq_zero_iff).mp hs
  · rintro ⟨hb, ha⟩
    rw [coneTensor_square_decomposition, (baseEnergy_eq_zero_iff b z v).mpr hb, ha]
    simp

theorem coneTensor_eq_radial_sq_iff_offAxis (n : ℕ) (hn : n ≠ 0)
    (b : SmoothMetric (n := 2) (Model 2)) (a : Model 2 → Model 2 →L[ℝ] ℝ)
    {z : Model 4} (hz : ¬ (z 2 = 0 ∧ z 3 = 0)) (v : Model 4) :
    coneTensor n b a z v v = radialCoefficient z v ^ 2 ↔
      baseCoordinates v = 0 ∧ angularCoefficient z v = 0 := by
  rw [coneTensor_eq_radial_sq_iff n hn b a (normalRadius_pos_of_offAxis hz) v]
  constructor
  · rintro ⟨hb, ha⟩
    exact ⟨hb, by simpa only [hb, map_zero, add_zero] using ha⟩
  · rintro ⟨hb, ha⟩
    exact ⟨hb, by simp only [hb, ha, map_zero, add_zero]⟩

end KnotHolonomy.ContractRevision20261125.P003.BoundaryConeRadialRigidity
