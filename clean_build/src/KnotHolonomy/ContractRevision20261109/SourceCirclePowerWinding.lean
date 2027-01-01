import KnotHolonomy.Topology.CircleFundamentalGroup
import TauCeti.AlgebraicTopology.FundamentalGroup.Basic

/-! The original positive Circle normalization sends the n-th power map
to multiplication by +n, proved through its actual real covering lift. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology unitInterval
namespace KnotHolonomy.ContractRevision20261109.SourceCirclePowerWinding
open KnotHolonomy.Topology.CircleFundamentalGroup

def circlePower (n : ℕ) : C(Circle, Circle) := ⟨fun c => c ^ n, continuous_id.pow n⟩

theorem circlePower_one (n : ℕ) : circlePower n 1 = 1 := by simp [circlePower]

theorem circle_exp_nat_mul (n : ℕ) (t : ℝ) : Circle.exp ((n : ℝ) * t) = (Circle.exp t) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [Nat.cast_add, Nat.cast_one, add_mul, one_mul, Circle.exp_add, ih, pow_succ]

def circleNTurnLoop (n : ℕ) : Path (1 : Circle) 1 where
  toFun t := Circle.exp ((n : ℝ) * (2 * Real.pi * (t : ℝ)))
  continuous_toFun := Circle.exp.continuous.comp
    (continuous_const.mul (continuous_const.mul continuous_subtype_val))
  source' := by simp
  target' := by simp [circle_exp_nat_mul]

def circleNTurnLift (n : ℕ) : Path (0 : ℝ) ((n : ℝ) * (2 * Real.pi)) where
  toFun t := (n : ℝ) * (2 * Real.pi * (t : ℝ))
  continuous_toFun := continuous_const.mul (continuous_const.mul continuous_subtype_val)
  source' := by simp
  target' := by simp

def circleNTurnClass (n : ℕ) : FundamentalGroup Circle (1 : Circle) :=
  FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (circleNTurnLoop n))

def circleNTurnFiber (n : ℕ) : Circle.exp ⁻¹' ({1} : Set Circle) :=
  ⟨(n : ℝ) * (2 * Real.pi), by simp [circle_exp_nat_mul]⟩

theorem circleNTurn_monodromy (n : ℕ) :
    Circle.isCoveringMap_exp.monodromy (circleNTurnClass n) zeroFiber = circleNTurnFiber n := by
  have hLift : (circleNTurnLift n).toContinuousMap =
      Circle.isCoveringMap_exp.liftPath (circleNTurnLoop n) 0 (by simp) := by
    apply (Circle.isCoveringMap_exp.eq_liftPath_iff' _).mpr
    exact ⟨rfl, (circleNTurnLift n).source⟩
  apply Subtype.ext
  change Circle.isCoveringMap_exp.liftPath (circleNTurnLoop n) 0 _ 1 = _
  rw [← hLift]
  simp [circleNTurnLift, circleNTurnFiber]

theorem circleNTurn_deck (n : ℕ) :
    fundamentalGroupEquivDeckOpp (circleNTurnClass n) =
      MulOpposite.op (Multiplicative.ofAdd (intDeckEquiv (n : ℤ))) := by
  change Circle.isAddQuotientCoveringMap_exp.fundamentalGroupToMulOpposite zeroFiber
    (circleNTurnClass n) = _
  apply Circle.isAddQuotientCoveringMap_exp.fundamentalGroupToMulOpposite_apply_eq_Iff.mpr
  rw [circleNTurn_monodromy]
  change (intDeckEquiv (n : ℤ) : ℝ) + 0 = (n : ℝ) * (2 * Real.pi)
  simp [intDeckEquiv_coe, zsmul_eq_mul]

theorem circleNTurn_winding (n : ℕ) :
    circlePi1EquivInt (circleNTurnClass n) = Multiplicative.ofAdd (n : ℤ) := by
  simp [circlePi1EquivInt, circleNTurn_deck]

def circlePowerPi1 (n : ℕ) : FundamentalGroup Circle (1 : Circle) →*
    FundamentalGroup Circle (1 : Circle) :=
  FundamentalGroup.mapOfEq (circlePower n) (circlePower_one n)

theorem circlePowerPi1_positive (n : ℕ) :
    circlePowerPi1 n positiveClass = circleNTurnClass n := by
  rw [circlePowerPi1, FundamentalGroup.mapOfEq_apply]
  change Path.Homotopic.Quotient.mk
    ((positiveLoop.map (circlePower n).continuous).cast
      (circlePower_one n).symm (circlePower_one n).symm) =
    Path.Homotopic.Quotient.mk (circleNTurnLoop n)
  apply congrArg Path.Homotopic.Quotient.mk
  apply Path.ext
  funext t
  change (Circle.exp (2 * Real.pi * (t : ℝ))) ^ n =
    Circle.exp ((n : ℝ) * (2 * Real.pi * (t : ℝ)))
  exact (circle_exp_nat_mul n _).symm

theorem circlePowerPi1_winding (n : ℕ) (g : FundamentalGroup Circle (1 : Circle)) :
    circlePi1EquivInt (circlePowerPi1 n g) = (circlePi1EquivInt g) ^ n := by
  let k : ℤ := Multiplicative.toAdd (circlePi1EquivInt g)
  have hg : g = positiveClass ^ k := by
    apply circlePi1EquivInt.injective
    rw [map_zpow, positive_generator_normalization]
    change Multiplicative.ofAdd k = Multiplicative.ofAdd (k • (1 : ℤ))
    simp
  rw [hg, map_zpow, map_zpow, circlePowerPi1_positive, circleNTurn_winding,
    map_zpow, positive_generator_normalization]
  change Multiplicative.ofAdd (k • (n : ℤ)) =
    Multiplicative.ofAdd (n • (k • (1 : ℤ)))
  simp [zsmul_eq_mul, nsmul_eq_mul, mul_comm]

#print axioms circleNTurn_winding
#print axioms circlePowerPi1_winding
end KnotHolonomy.ContractRevision20261109.SourceCirclePowerWinding
