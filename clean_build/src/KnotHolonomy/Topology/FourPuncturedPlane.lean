import KnotHolonomy.Family.DoubleTwistOverlapRetraction
import KnotHolonomy.Topology.CircleFundamentalGroup
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! Actual topology and explicit meridians of the four-punctured overlap plane.
The space and basepoint are the frozen overlap definitions. No free-group
presentation or generator completeness is asserted in this file. -/

noncomputable section
open Set Function
open scoped unitInterval
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.Topology.FourPuncturedPlane

open KnotHolonomy.Family.DoubleTwistComplementCover
open KnotHolonomy.Family.DoubleTwistOverlapRetraction
open CircleFundamentalGroup

/-- The genuine four-puncture complement is path connected. -/
theorem puncturedPlane_isPathConnected : IsPathConnected (range puncture)ᶜ := by
  apply (Set.finite_range puncture).countable.isPathConnected_compl_of_one_lt_rank
  norm_num [Plane, rank_fin_fun]

instance puncturedPlanePathConnected : PathConnectedSpace PuncturedPlane :=
  isPathConnected_iff_pathConnectedSpace.mp puncturedPlane_isPathConnected

/-- A radius small enough to separate the four actual collinear punctures. -/
def meridianRadius : ℝ := 1 / 4

private theorem shifted_ne (j k : Fin 4) :
    cutY j + meridianRadius ≠ cutY k := by
  fin_cases j <;> fin_cases k <;> norm_num [cutY, meridianRadius]

/-- Every point above or below the puncture axis avoids all four punctures. -/
theorem offAxis_avoids (x h : ℝ) (hh : h ≠ 0) : ![x, h] ∉ range puncture := by
  rintro ⟨j, hj⟩
  have hz := congrFun hj 1
  simp [puncture] at hz
  exact hh hz.symm

/-- The vertical meridian access lines never hit any puncture. -/
theorem shifted_avoids (j : Fin 4) (h : ℝ) :
    ![cutY j + meridianRadius, h] ∉ range puncture := by
  rintro ⟨k, hk⟩
  have hx := congrFun hk 0
  simp [puncture] at hx
  exact shifted_ne j k hx.symm

/-- The actual small Euclidean circle about a specified puncture. -/
def circleAround (j : Fin 4) (z : Circle) : PuncturedPlane :=
  ⟨![cutY j + meridianRadius * (z : ℂ).re,
      meridianRadius * (z : ℂ).im], by
    rintro ⟨k, hk⟩
    have hx := congrFun hk 0
    have hy := congrFun hk 1
    have hu := Circle.normSq_coe z
    simp only [puncture, Matrix.cons_val_zero, Matrix.cons_val_one] at hx hy
    simp only [Complex.normSq_apply] at hu
    fin_cases j <;> fin_cases k <;>
      norm_num [cutY, meridianRadius] at hx hy <;> nlinarith⟩

theorem circleAround_continuous (j : Fin 4) : Continuous (circleAround j) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro a
  fin_cases a <;> simp <;> fun_prop

def circleAroundMap (j : Fin 4) : C(Circle, PuncturedPlane) :=
  ⟨circleAround j, circleAround_continuous j⟩

/-- The rightmost point of the actual small circle. -/
def meridianPoint (j : Fin 4) : PuncturedPlane := circleAround j 1

@[simp] theorem meridianPoint_val (j : Fin 4) :
    (meridianPoint j : Plane) = ![cutY j + meridianRadius, 0] := by
  simp [meridianPoint, circleAround]

/-- The access point directly above the rightmost point of the small circle. -/
def upperPoint (j : Fin 4) : PuncturedPlane :=
  ⟨![cutY j + meridianRadius, 1], offAxis_avoids _ _ one_ne_zero⟩

/-- The horizontal access path starts at the frozen overlap basepoint `(0,1)`. -/
def upperWhisker (j : Fin 4) : Path planeBasePoint (upperPoint j) where
  toFun t := ⟨![(t : ℝ) * (cutY j + meridianRadius), 1],
    offAxis_avoids _ _ one_ne_zero⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro a
    fin_cases a <;> simp <;> fun_prop
  source' := by
    apply Subtype.ext
    ext a
    fin_cases a <;> simp [planeBasePoint]
  target' := by
    apply Subtype.ext
    ext a
    fin_cases a <;> simp [upperPoint]

/-- The vertical access path stays on a line disjoint from the punctures. -/
def downWhisker (j : Fin 4) : Path (upperPoint j) (meridianPoint j) where
  toFun t := ⟨![cutY j + meridianRadius, 1 - (t : ℝ)], shifted_avoids j _⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro a
    fin_cases a <;> simp <;> fun_prop
  source' := by
    apply Subtype.ext
    ext a
    fin_cases a <;> simp [upperPoint]
  target' := by
    apply Subtype.ext
    rw [meridianPoint_val]
    ext a
    fin_cases a <;> simp

def baseWhisker (j : Fin 4) : Path planeBasePoint (meridianPoint j) :=
  (upperWhisker j).trans (downWhisker j)

/-- A genuine counterclockwise turn of the actual radius-quarter circle. -/
def smallCircleLoop (j : Fin 4) : Path (meridianPoint j) (meridianPoint j) :=
  positiveLoop.map (circleAround_continuous j)

/-- Access path, one positive turn, then the same access path in reverse. -/
def meridianLoop (j : Fin 4) : Path planeBasePoint planeBasePoint :=
  (baseWhisker j).trans ((smallCircleLoop j).trans (baseWhisker j).symm)

def meridianClass (j : Fin 4) : FundamentalGroup PuncturedPlane planeBasePoint :=
  FundamentalGroup.fromPath ⟦meridianLoop j⟧

/-- Actual circle inclusion followed by actual based-path transport. -/
def circleToPlaneGroup (j : Fin 4) :
    FundamentalGroup Circle (1 : Circle) →*
      FundamentalGroup PuncturedPlane planeBasePoint :=
  (FundamentalGroup.fundamentalGroupMulEquivOfPath (baseWhisker j).symm).toMonoidHom.comp
    (FundamentalGroup.map (circleAroundMap j) (1 : Circle))

/-- The inclusion/transport homomorphism sends the proved positive circle
class to the explicitly drawn meridian. The order follows Mathlib's actual
path concatenation convention. -/
theorem circleToPlaneGroup_positive (j : Fin 4) :
    circleToPlaneGroup j positiveClass = meridianClass j := by
  change Path.Homotopic.Quotient.mk (((baseWhisker j).symm.symm).trans
    ((smallCircleLoop j).trans (baseWhisker j).symm)) = _
  rw [Path.symm_symm]
  rfl

/-- An actual integer homomorphism for each specified meridian. -/
def integerMeridian (j : Fin 4) :
    Multiplicative ℤ →* FundamentalGroup PuncturedPlane planeBasePoint :=
  (circleToPlaneGroup j).comp circlePi1EquivInt.symm.toMonoidHom

@[simp] theorem integerMeridian_one (j : Fin 4) :
    integerMeridian j (Multiplicative.ofAdd (1 : ℤ)) = meridianClass j := by
  rw [integerMeridian, MonoidHom.comp_apply]
  rw [← positive_generator_normalization]
  change circleToPlaneGroup j (circlePi1EquivInt.symm (circlePi1EquivInt positiveClass)) = _
  rw [MulEquiv.symm_apply_apply]
  exact circleToPlaneGroup_positive j

end KnotHolonomy.Topology.FourPuncturedPlane



