import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Algebra.Group.Equiv.Opposite
import Mathlib.Algebra.Group.Equiv.TypeTags
import Mathlib.Algebra.Group.Subgroup.ZPowers.Lemmas
import Mathlib.Algebra.Group.Subgroup.Ker

/-!
# Actual fundamental group of the circle, with positive generator normalization

The equivalence is built from the actual exponential quotient covering of the
circle and contractibility of the real covering space. Mathlib multiplies loop
classes in reverse path-concatenation order, hence the covering first produces
an opposite deck group. The deck group is abelian, so `opMulEquiv.symm` removes
that opposite without changing endpoint values. A genuine lifted positive
loop fixes the generator sign; no winding or fundamental-group certificate
is an input.
-/

noncomputable section
open Set Function Topology unitInterval
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.Topology.CircleFundamentalGroup

/-- The actual additive deck subgroup of the real exponential covering. -/
abbrev Deck := AddSubgroup.zmultiples (2 * Real.pi)

private theorem deckHom_injective :
    Injective (zmultiplesHom ℝ (2 * Real.pi)) := by
  intro m n h
  apply smul_left_injective ℤ Real.two_pi_pos.ne'
  exact h

/-- A native range isomorphism identifies the actual deck subgroup with integers. -/
def intDeckEquiv : ℤ ≃+ Deck :=
  AddMonoidHom.ofInjective deckHom_injective

@[simp] theorem intDeckEquiv_coe (n : ℤ) :
    (intDeckEquiv n : ℝ) = n • (2 * Real.pi) := rfl

/-- The actual lift of the circle basepoint `1` is `0`. -/
def zeroFiber : Circle.exp ⁻¹' ({1} : Set Circle) := ⟨0, by simp⟩

/-- The actual based positive loop, traversed counterclockwise once. -/
def positiveLoop : Path (1 : Circle) 1 where
  toFun t := Circle.exp (2 * Real.pi * (t : ℝ))
  continuous_toFun := Circle.exp.continuous.comp (continuous_const.mul continuous_subtype_val)
  source' := by simp
  target' := by simp

@[simp] theorem positiveLoop_apply (t : I) :
    positiveLoop t = Circle.exp (2 * Real.pi * (t : ℝ)) := rfl

/-- Its actual class in Mathlib's fundamental group. -/
def positiveClass : FundamentalGroup Circle (1 : Circle) :=
  FundamentalGroup.fromPath ⟦positiveLoop⟧

/-- The genuine lift of the positive loop starts at `0` and ends at `2π`. -/
def positiveLift : Path (0 : ℝ) (2 * Real.pi) where
  toFun t := 2 * Real.pi * (t : ℝ)
  continuous_toFun := continuous_const.mul continuous_subtype_val
  source' := by simp
  target' := by simp

/-- The actual target point of the lift belongs to the same exponential fiber. -/
def positiveFiber : Circle.exp ⁻¹' ({1} : Set Circle) :=
  ⟨2 * Real.pi, by simp⟩

/-- Actual path-lift uniqueness identifies monodromy with the proved endpoint. -/
theorem positive_monodromy :
    Circle.isCoveringMap_exp.monodromy positiveClass zeroFiber = positiveFiber := by
  have hLift : positiveLift.toContinuousMap =
      Circle.isCoveringMap_exp.liftPath positiveLoop 0 (by simp) := by
    apply (Circle.isCoveringMap_exp.eq_liftPath_iff' _).mpr
    constructor
    · rfl
    · exact positiveLift.source
  apply Subtype.ext
  change Circle.isCoveringMap_exp.liftPath positiveLoop 0 _ 1 = 2 * Real.pi
  rw [← hLift]
  simp [positiveLift]

/-- The actual fundamental-group equivalence, retaining the intermediate opposite. -/
def fundamentalGroupEquivDeckOpp :
    FundamentalGroup Circle (1 : Circle) ≃* (Multiplicative Deck)ᵐᵒᵖ :=
  Circle.isAddQuotientCoveringMap_exp.fundamentalGroupEquiv zeroFiber

/-- The actual group isomorphism to integers uses commutativity to remove the
opposite deck group, preserving its generator orientation. -/
def circlePi1EquivInt : FundamentalGroup Circle (1 : Circle) ≃* Multiplicative ℤ :=
  fundamentalGroupEquivDeckOpp.trans
    (MulOpposite.opMulEquiv.symm.trans intDeckEquiv.symm.toMultiplicative)

/-- Positive monodromy is translation by the actual deck generator `2π`. -/
theorem positive_deck_normalization :
    fundamentalGroupEquivDeckOpp positiveClass =
      MulOpposite.op (Multiplicative.ofAdd (intDeckEquiv 1)) := by
  change Circle.isAddQuotientCoveringMap_exp.fundamentalGroupToMulOpposite zeroFiber
      positiveClass = _
  apply Circle.isAddQuotientCoveringMap_exp.fundamentalGroupToMulOpposite_apply_eq_Iff.mpr
  rw [positive_monodromy]
  change (intDeckEquiv 1 : ℝ) + 0 = 2 * Real.pi
  simp

/-- The actual counterclockwise one-turn loop is exactly the positive integer generator. -/
theorem positive_generator_normalization :
    circlePi1EquivInt positiveClass = Multiplicative.ofAdd (1 : ℤ) := by
  simp [circlePi1EquivInt, positive_deck_normalization]

/-- The reversed loop class is the negative integer generator. -/
theorem negative_generator_normalization :
    circlePi1EquivInt positiveClass⁻¹ = Multiplicative.ofAdd (-1 : ℤ) := by
  rw [map_inv, positive_generator_normalization]
  rfl

/-- Mathlib's actual product convention, recorded explicitly for later meridians. -/
theorem class_product_order (p q : FundamentalGroup Circle (1 : Circle)) :
    p * q = q.toPath.trans p.toPath := rfl

end KnotHolonomy.Topology.CircleFundamentalGroup

