import KnotHolonomy.Topology.CircleFundamentalGroup

/-! Actual continuous angle traces and integer winding, using the real
exponential covering and the existing positive circle generator. The caller
must prove the literal trace and endpoints; no boundary-word input is supplied. -/
noncomputable section
open Set Function Topology
open scoped unitInterval
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
namespace KnotHolonomy.Topology.CircleAngleWinding
open CircleFundamentalGroup

variable (n : ℤ) (θ : C(unitInterval, ℝ)) (hzero : θ 0 = 0)
  (hend : θ 1 = n • (2 * Real.pi))

/-- The literal exponential of the actual continuous angle trace. -/
def angleLoop : Path (1 : Circle) 1 where
  toFun t := Circle.exp (θ t)
  continuous_toFun := Circle.exp.continuous.comp θ.continuous
  source' := by rw [hzero]; exact Circle.exp_zero
  target' := by rw [hend]; simp

/-- The genuine real lift has exactly the supplied actual endpoints. -/
def angleLift : Path (0 : ℝ) (n • (2 * Real.pi)) where
  toFun t := θ t
  continuous_toFun := θ.continuous
  source' := hzero
  target' := hend

def angleClass : FundamentalGroup Circle (1 : Circle) :=
  FundamentalGroup.fromPath ⟦angleLoop n θ hzero hend⟧

/-- Actual path-lift uniqueness computes monodromy from the literal endpoint. -/
theorem angle_monodromy :
    Circle.isCoveringMap_exp.monodromy (angleClass n θ hzero hend) zeroFiber =
      (⟨n • (2 * Real.pi), by simp⟩ : Circle.exp ⁻¹' ({1} : Set Circle)) := by
  have hLift : (angleLift n θ hzero hend).toContinuousMap =
      Circle.isCoveringMap_exp.liftPath (angleLoop n θ hzero hend) 0 (by simp) := by
    apply (Circle.isCoveringMap_exp.eq_liftPath_iff' _).mpr
    constructor
    · rfl
    · exact (angleLift n θ hzero hend).source
  apply Subtype.ext
  change Circle.isCoveringMap_exp.liftPath (angleLoop n θ hzero hend) 0 _ 1 = n • (2 * Real.pi)
  rw [← hLift]
  exact (angleLift n θ hzero hend).target

/-- The actual deck element is the existing integer deck image. -/
theorem angle_deck :
    fundamentalGroupEquivDeckOpp (angleClass n θ hzero hend) =
      MulOpposite.op (Multiplicative.ofAdd (intDeckEquiv n)) := by
  change Circle.isAddQuotientCoveringMap_exp.fundamentalGroupToMulOpposite zeroFiber
    (angleClass n θ hzero hend) = _
  apply Circle.isAddQuotientCoveringMap_exp.fundamentalGroupToMulOpposite_apply_eq_Iff.mpr
  rw [angle_monodromy]
  change (intDeckEquiv n : ℝ) + 0 = n • (2 * Real.pi)
  simp

/-- Native winding under the already proved actual circle fundamental-group equivalence. -/
theorem angle_integer :
    circlePi1EquivInt (angleClass n θ hzero hend) = Multiplicative.ofAdd n := by
  simp [circlePi1EquivInt, angle_deck]

/-- Every actual continuous trace with these literal endpoints is the exact integer power. -/
theorem angleClass_eq_positive_zpow :
    angleClass n θ hzero hend = positiveClass ^ n := by
  apply circlePi1EquivInt.injective
  rw [angle_integer, map_zpow, positive_generator_normalization]
  change Multiplicative.ofAdd n = Multiplicative.ofAdd (n • (1 : ℤ))
  simp

/-- Actual induced homomorphisms retain the exact sign and integer power. -/
theorem hom_angleClass_eq {G : Type*} [Group G]
    (h : FundamentalGroup Circle (1 : Circle) →* G) :
    h (angleClass n θ hzero hend) = h positiveClass ^ n := by
  rw [angleClass_eq_positive_zpow, map_zpow]

/-- Zero endpoint gives the actual identity class. -/
theorem angleClass_zero (θ : C(unitInterval, ℝ)) (hzero : θ 0 = 0) (hend : θ 1 = 0) :
    angleClass 0 θ hzero (by simpa using hend) = 1 := by
  rw [angleClass_eq_positive_zpow]
  exact zpow_zero _

/-- Negative one endpoint gives the actual inverse of the positive generator. -/
theorem angleClass_minus_one (θ : C(unitInterval, ℝ)) (hzero : θ 0 = 0)
    (hend : θ 1 = -(2 * Real.pi)) :
    angleClass (-1) θ hzero (by simpa using hend) = positiveClass⁻¹ := by
  rw [angleClass_eq_positive_zpow]
  exact zpow_neg_one _

end KnotHolonomy.Topology.CircleAngleWinding

