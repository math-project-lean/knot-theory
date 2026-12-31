import KnotHolonomy.ProofExecution20261018.Task0302ActualBandTransverseFrame

/-!
# Nonzero actual transverse phase points avoid the entire graph core

The physical-width positivity comes from the original cap-adapted strip's
strict monotonicity.  A nonzero transverse radius in the literal y/z plane
cannot meet any point of the whole graph core: equality of x fixes the core
clock, and equality of y and z would force a unit complex phase to be zero.
The whole Bowl separation is a separate geometric supplier.
-/

noncomputable section
set_option autoImplicit false
open Set Function Topology

namespace KnotHolonomy.ProofExecution20261018.Task0302.TransverseGraphSeparation

open KnotHolonomy.Geometry KnotHolonomy.Family
open DoubleTwistLayout DoubleTwistSeifertPositiveBandPreparation
open DoubleTwistSeifertOuterPlanarCarrier
open DoubleTwistSeifertPositiveBandSurface
open DoubleTwistCrossingIndex
open ActualBandParallelStrip ActualBandTransverseFrame

local notation "R3" => Fin 3 → ℝ
variable (m : ℕ) (hm : 0 < m)

theorem expandedWidth_pos (t : unitInterval) (y : PhysicalWidth m hm)
    (hy : 0 < (y : ℝ)) : 0 < (expandedWidth m hm t (y : ℝ) : ℝ) := by
  have hlt : zeroPhysicalWidth m hm < y := hy
  have hh := interpolatedWidth_strictMono m hm t hlt
  change (interpolatedWidth m hm (t, zeroPhysicalWidth m hm) : ℝ) <
    (interpolatedWidth m hm (t, y) : ℝ) at hh
  rw [← expandedWidth_eq_actual, ← expandedWidth_eq_actual] at hh
  have hz : (zeroPhysicalWidth m hm : ℝ) = 0 := rfl
  rw [hz, expandedWidth_zero] at hh
  exact hh

theorem expandedWidth_ne_zero (t : unitInterval) (y : PhysicalWidth m hm)
    (hy : 0 < (y : ℝ)) : (expandedWidth m hm t (y : ℝ) : ℝ) ≠ 0 :=
  (expandedWidth_pos m hm t y hy).ne'

/-- The entire actual untrimmed graph, with a freely variable graph height. -/
def graphCore (κ s : ℝ) : R3 :=
  ![physicalTranslation m (Fin.rev (0 : Fin 2)) 0 + s,
    physicalTranslation m (Fin.rev (0 : Fin 2)) 1,
    κ * positiveHeight m hm s]

/-- A literal y/z transverse phase displacement, without choosing a tangent
frame or assuming a tubular-neighborhood theorem. -/
def graphTransversePoint (κ s a : ℝ) (z : Circle) : R3 :=
  ![physicalTranslation m (Fin.rev (0 : Fin 2)) 0 + s,
    physicalTranslation m (Fin.rev (0 : Fin 2)) 1 + a * (z : ℂ).re,
    κ * positiveHeight m hm s + a * (z : ℂ).im]

theorem graphTransversePoint_ne_graphCore (κ s a : ℝ) (ha : a ≠ 0)
    (z : Circle) (r : ℝ) : graphTransversePoint m hm κ s a z ≠ graphCore m hm κ r := by
  intro he
  have hx := congrFun he 0
  have hy := congrFun he 1
  have hz := congrFun he 2
  change physicalTranslation m (Fin.rev (0 : Fin 2)) 0 + s =
    physicalTranslation m (Fin.rev (0 : Fin 2)) 0 + r at hx
  change physicalTranslation m (Fin.rev (0 : Fin 2)) 1 + a * (z : ℂ).re =
    physicalTranslation m (Fin.rev (0 : Fin 2)) 1 at hy
  change κ * positiveHeight m hm s + a * (z : ℂ).im = κ * positiveHeight m hm r at hz
  have hsr : s = r := by linarith
  subst r
  have hre : (z : ℂ).re = 0 := (mul_eq_zero.mp (by linarith : a * (z : ℂ).re = 0)).resolve_left ha
  have him : (z : ℂ).im = 0 := (mul_eq_zero.mp (by linarith : a * (z : ℂ).im = 0)).resolve_left ha
  have hzero : (z : ℂ) = 0 := Complex.ext hre him
  have hn := Circle.norm_coe z
  rw [hzero, norm_zero] at hn
  exact zero_ne_one hn

theorem graphTransversePoint_not_mem_coreRange (κ s a : ℝ) (ha : a ≠ 0) (z : Circle) :
    graphTransversePoint m hm κ s a z ∉ Set.range (graphCore m hm κ) := by
  rintro ⟨r, hr⟩
  exact graphTransversePoint_ne_graphCore m hm κ s a ha z r hr.symm

end KnotHolonomy.ProofExecution20261018.Task0302.TransverseGraphSeparation
