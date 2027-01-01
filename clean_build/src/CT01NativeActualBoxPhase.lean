import CT01NativeOpenEdgeClock
noncomputable section
set_option autoImplicit false
open Set Function Manifold
open KnotHolonomy.Geometry.SeifertPositiveSurfaceSpine
open KnotHolonomy.Topology.FiniteMultigraphRealization
open KnotHolonomy.Family.DoubleTwistSeifertPositiveBandSurface
open KnotHolonomy.Family.DoubleTwistSeifertBandLocalGeometry
open KnotHolonomy.Family.DoubleTwistSeifertBandDomain
open KnotHolonomy.Family.DoubleTwistSeifertCarrierEndTrimming
open KnotHolonomy.Family.DoubleTwistLayout
open KnotHolonomy.Family.DoubleTwistCrossingIndex
open KnotHolonomy.Family.SmoothTwistBox
namespace CT01NativeActualBoxPhase

#print boxBandSource
#check boxBandSource_eq_preimage

def sourceBandClock (m : ℕ) (hm : 0 < m) (w : Width) (u : unitInterval) : ℝ :=
  firstWidthClock m hm w + (lastWidthClock m hm w - firstWidthClock m hm w) * u.val

def rawBandPhase (m : ℕ) (hm : 0 < m) (p i : Fin 2) (w : Width) (u : unitInterval) : ℝ :=
  traversalClock m (physicalBoxTraversal p i) (sourceBandClock m hm w u)

theorem sourceBandClock_strictMono (m : ℕ) (hm : 0 < m) (w : Width)
    (h : firstWidthClock m hm w < lastWidthClock m hm w) :
    StrictMono (sourceBandClock m hm w) := by
  intro a b hab
  have hreal : a.val < b.val := hab
  unfold sourceBandClock
  exact add_lt_add_right (mul_lt_mul_of_pos_left hreal (sub_pos.mpr h)) _

theorem sourceBandClock_closed_box (m : ℕ) (hm : 0 < m) (w : Width) (u : unitInterval) :
    sourceBandClock m hm w u ∈ Icc (-1) (width m - 1) := by
  have htop : bandRectanglePoint m hm (u,w) ∈ boxBandSource m :=
    trimmedBandSource_subset_boxBand m hm (bandRectanglePoint_mem m hm (u,w))
  have hc : (bandRectanglePoint m hm (u,w)).ofLp 0 ∈ Icc (-1) (width m - 1) := htop.1
  rw [bandRectanglePoint_clock] at hc
  exact hc

/-- Exact particular long-side formula, with the native closed box support
spelled out so it can be proved independently of the angular parameter. -/
theorem actual_ribbon_phase_in_same_carrier
    (m : ℕ) (hm : 0 < m) (p i : Fin 2) (w : Width) (u : unitInterval)
    (hw : w.val = strandSign i)
    (hs : sourceBandClock m hm w u ∈ Icc (-1) (width m - 1)) :
    positiveBoundaryCircleMap m hm (Circle.exp (2 * Real.pi / period m * rawBandPhase m hm p i w u)) =
    bandSquare m hm p (u,w) := by
  have hr : ribbonEdge i (sourceBandClock m hm w u) =
      bandCoordinates.symm (sourceBandClock m hm w u,w.val) := by
    rw [hw]
    apply bandCoordinates.injective
    rw [Homeomorph.apply_symm_apply]
    rfl
  have hchart : (bandRectangleHomeomorph m hm (u,w)).val =
      ribbonEdge i (sourceBandClock m hm w u) :=
    (bandRectangleHomeomorph_formula m hm (u,w)).trans hr.symm
  apply Subtype.ext
  exact (finalBoundary_box_clock m hm p i (sourceBandClock m hm w u) hs).trans
    (congrArg (finalBand m hm p) hchart.symm)

theorem actual_ribbon_phase_retract
    (m : ℕ) (hm : 0 < m) (p i : Fin 2) (w : Width) (u : unitInterval)
    (hw : w.val = strandSign i) :
    surfaceRho m hm
      (positiveBoundaryCircleMap m hm (Circle.exp (2 * Real.pi / period m * rawBandPhase m hm p i w u))) =
    edgeMap source target p u :=
  (congrArg (surfaceRho m hm)
    (actual_ribbon_phase_in_same_carrier m hm p i w u hw (sourceBandClock_closed_box m hm w u))).trans
    (surfaceRho_band m hm p (u,w))

#print axioms sourceBandClock_strictMono
#print axioms sourceBandClock_closed_box
#print axioms actual_ribbon_phase_in_same_carrier
#print axioms actual_ribbon_phase_retract
end CT01NativeActualBoxPhase
