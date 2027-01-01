import GP041080ActualClockConjugationV2

noncomputable section
set_option autoImplicit false

open KnotHolonomy.ContractRevision20261110.SourceNativeComplexCover
open KnotHolonomy.ContractRevision20261109.SourceCirclePowerWinding
open KnotHolonomy.Topology.CircleFundamentalGroup

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P019Clock

/-- The restriction of the original radial native projection to the actual unit circle. -/
def nativeCircleMap (n : ℕ) : C(Circle, Circle) where
  toFun z := ⟨nativeComplexCover n z, by
    change dist (nativeComplexCover n z) 0 = 1
    rw [dist_zero_right, nativeComplexCover_norm, Circle.norm_coe]⟩
  continuous_toFun := ((nativeComplexCover_continuous n).comp continuous_subtype_val).subtype_mk _

theorem nativeCircleMap_coe (n : ℕ) (z : Circle) :
    (nativeCircleMap n z : ℂ) = nativeComplexCover n z := rfl

theorem nativeCircleMap_eq_original_power (n : ℕ) :
    nativeCircleMap n = circlePower n := by
  ext z
  exact GP041074.original_unit_circle_clock n z (Circle.norm_coe z)

theorem nativeCircleMap_one (n : ℕ) : nativeCircleMap n 1 = 1 := by
  rw [nativeCircleMap_eq_original_power]
  exact circlePower_one n

/-- Actual induced map on the original, positively normalized fundamental group. -/
def nativeCirclePi1 (n : ℕ) : FundamentalGroup Circle 1 →* FundamentalGroup Circle 1 :=
  FundamentalGroup.mapOfEq (nativeCircleMap n) (nativeCircleMap_one n)

theorem nativeCirclePi1_eq (n : ℕ) : nativeCirclePi1 n = circlePowerPi1 n := by
  unfold nativeCirclePi1 circlePowerPi1
  congr 1
  exact nativeCircleMap_eq_original_power n

/-- Degree n is the image of the positive generator, with the original normalization. -/
theorem nativeCircle_degree (n : ℕ) :
    circlePi1EquivInt (nativeCirclePi1 n positiveClass) = Multiplicative.ofAdd (n : ℤ) := by
  rw [nativeCirclePi1_eq, circlePowerPi1_positive, circleNTurn_winding]

theorem nativeCircle_all_winding (n : ℕ) (g : FundamentalGroup Circle 1) :
    circlePi1EquivInt (nativeCirclePi1 n g) = circlePi1EquivInt g ^ n := by
  rw [nativeCirclePi1_eq]
  exact circlePowerPi1_winding n g

/-- No extra factor, reflection, or radius change is inserted into the clock. -/
theorem native_positive_radius_circle (n : ℕ) (r : ℝ) (hr : 0 < r) (z : Circle) :
    nativeComplexCover n (r • (z : ℂ)) = r • (nativeCircleMap n z : ℂ) := by
  rw [nativeCircleMap_coe, GP041074.original_unit_circle_clock n z (Circle.norm_coe z)]
  exact GP041074.original_positive_radius_clock n r hr z (Circle.norm_coe z)

theorem native_radius_circle (n : ℕ) (r : ℝ) (hr : 0 < r) (z : Circle) :
    ‖nativeComplexCover n (r • (z : ℂ))‖ = r := by
  rw [nativeComplexCover_norm, norm_smul, Circle.norm_coe, mul_one]
  exact abs_of_pos hr

theorem native_rotation (n : ℕ) (u z : ℂ) (hu : ‖u‖ = 1) :
    nativeComplexCover n (u * z) = u ^ n * nativeComplexCover n z := by
  rw [nativeComplexCover_mul, GP041074.original_unit_circle_clock n u hu]

theorem native_angle (n : ℕ) (r : ℝ) (hr : 0 < r) (theta : ℝ) :
    nativeComplexCover n (r • (Circle.exp theta : ℂ)) =
      r • (Circle.exp ((n : ℝ) * theta) : ℂ) := by
  rw [GP041074.original_positive_radius_clock n r hr _ (Circle.norm_coe _)]
  rw [Circle.exp_natCast_mul, Circle.coe_pow]

theorem native_angle_rotation (n : ℕ) (alpha : ℝ) (z : ℂ) :
    nativeComplexCover n ((Circle.exp alpha : ℂ) * z) =
      (Circle.exp ((n : ℝ) * alpha) : ℂ) * nativeComplexCover n z := by
  rw [native_rotation n _ z (Circle.norm_coe _), Circle.exp_natCast_mul, Circle.coe_pow]

/-- The literal lift of the angle traverses n full positive turns per source turn. -/
theorem native_angle_lift_increment (n : ℕ) (theta : ℝ) :
    (n : ℝ) * (theta + 2 * Real.pi) =
      (n : ℝ) * theta + (n : ℝ) * (2 * Real.pi) := by ring

theorem native_degree_two :
    circlePi1EquivInt (nativeCirclePi1 2 positiveClass) = Multiplicative.ofAdd (2 : ℤ) :=
  nativeCircle_degree 2

#print axioms nativeCircle_degree
#print axioms native_positive_radius_circle
#print axioms native_rotation
#print axioms native_angle
#print axioms native_degree_two

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P019Clock
