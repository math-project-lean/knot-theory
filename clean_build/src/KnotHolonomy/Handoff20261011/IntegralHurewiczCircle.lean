import KnotHolonomy.Handoff20261011.IntegralHurewiczEquiv
import KnotHolonomy.Handoff20261011.IntegralHurewiczTorusCover
import KnotHolonomy.Topology.CircleFundamentalGroup

/-!
# Exact integer H1 of the original positive circle and quotient clock

The actual circle covering computes its original fundamental group. The
proved integral Hurewicz inverse transfers this to the original integer
singular carrier, and the literal positive loop fixes the generator sign.
-/
noncomputable section
open CategoryTheory ContinuousMap
open scoped Topology
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.Handoff20261011.IntegralHurewiczCircle
open IntegralSingularLoopClass IntegralHurewiczBackward IntegralHurewiczEquiv
open IntegralHurewiczTorusCover DifferentialGeometry.Topology
open KnotHolonomy.Topology.CircleFundamentalGroup

/-- Coordinates of the original abelianized circle fundamental group. -/
def circleAbelianCoordinatesZ : AbelianLoopModuleZ (1 : Circle) ≃ₗ[ℤ] ℤ :=
  (circlePi1EquivInt.abelianizationCongr.trans
    (Abelianization.equivOfComm (H := Multiplicative ℤ)).symm).toAdditiveLeft.toIntLinearEquiv

@[simp] theorem circleAbelianCoordinatesZ_positive :
    circleAbelianCoordinatesZ (Additive.ofMul (Abelianization.of positiveClass)) = 1 := by
  change Multiplicative.toAdd ((Abelianization.equivOfComm (H := Multiplicative ℤ)).symm
    (circlePi1EquivInt.abelianizationCongr (Abelianization.of positiveClass))) = 1
  rw [abelianizationCongr_of, positive_generator_normalization]
  rfl

/-- The native integer H1 is computed from both proved Hurewicz inverse laws. -/
def circleH1CoordinatesZ : H1Z Circle ≃ₗ[ℤ] ℤ :=
  (degreeOneHurewiczZ (1 : Circle)).symm.trans circleAbelianCoordinatesZ

/-- The literal counterclockwise singular loop class has coordinate +1. -/
@[simp] theorem circleH1CoordinatesZ_positive :
    circleH1CoordinatesZ (loopClassZ positiveLoop) = 1 := by
  rw [← degreeOneHurewiczZ_loop (1 : Circle) positiveLoop]
  change circleAbelianCoordinatesZ
    ((degreeOneHurewiczZ (1 : Circle)).symm
      (degreeOneHurewiczZ (1 : Circle)
        (Additive.ofMul (Abelianization.of positiveClass)))) = 1
  rw [LinearEquiv.symm_apply_apply, circleAbelianCoordinatesZ_positive]

/-- Every actual integer H1 class is an integer multiple of that original positive loop. -/
theorem circleH1_positive_spansZ (h : H1Z Circle) :
    circleH1CoordinatesZ h • loopClassZ positiveLoop = h := by
  apply circleH1CoordinatesZ.injective
  rw [map_zsmul, circleH1CoordinatesZ_positive]
  simp

/-- Exact native H1 coordinates of the original period-one quotient clock. -/
def clockH1CoordinatesZ : H1Z ClockZ ≃ₗ[ℤ] ℤ :=
  (homotopyEquivHnZLinearEquiv 1
    (AddCircle.homeomorphCircle (T := 1) one_ne_zero).toHomotopyEquiv).trans circleH1CoordinatesZ

end KnotHolonomy.Handoff20261011.IntegralHurewiczCircle
