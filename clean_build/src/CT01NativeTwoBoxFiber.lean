import CT01NativeActualBoxPhase
import CT01NativeEdgeBoundaryWidth
noncomputable section
set_option autoImplicit false
open Set Manifold
open KnotHolonomy.Geometry.SeifertPositiveSurfaceSpine
open KnotHolonomy.Topology.FiniteMultigraphRealization
open KnotHolonomy.Family.DoubleTwistSeifertPositiveBandSurface
open KnotHolonomy.Family.DoubleTwistLayout
open KnotHolonomy.Family.SmoothTwistBox
open CT01NativeActualBoxPhase CT01NativeEdgeBoundaryWidth
namespace CT01NativeTwoBoxFiber

def nativeSideWidth (i : Fin 2) : Width := if i = 0 then upperWidth else lowerWidth
theorem nativeSideWidth_val (i : Fin 2) : (nativeSideWidth i).val = strandSign i := by
  unfold nativeSideWidth strandSign
  split_ifs <;> rfl

def nativePhaseCircle (m : ℕ) (hm : 0 < m) (p i : Fin 2) (u : unitInterval) : Circle :=
  Circle.exp (2 * Real.pi / period m * rawBandPhase m hm p i (nativeSideWidth i) u)

theorem nativePhase_point (m : ℕ) (hm : 0 < m) (p i : Fin 2) (u : unitInterval) :
    positiveBoundaryCircleMap m hm (nativePhaseCircle m hm p i u) =
      bandSquare m hm p (u, nativeSideWidth i) :=
  actual_ribbon_phase_in_same_carrier m hm p i _ u (nativeSideWidth_val i)
    (sourceBandClock_closed_box m hm _ u)

/-- No other native box, rounded end or bowl passage contributes at this
literal graph-edge value. Both source angles are now the explicit raw phases. -/
theorem finalized_boundary_exact_phase_fiber (m : ℕ) (hm : 0 < m) (p : Fin 2)
    (u : unitInterval) (hu₀ : 0 < u.val) (hu₁ : u.val < 1) (θ : Circle) :
    surfaceRho m hm (positiveBoundaryCircleMap m hm θ) = edgeMap source target p u ↔
      θ = nativePhaseCircle m hm p 0 u ∨ θ = nativePhaseCircle m hm p 1 u := by
  let _ := positiveChartedSpace m hm
  refine (CT01NativeOpenEdgeClock.native_retract_fiber_at_open_edge m hm p u hu₀ hu₁
      (positiveBoundaryCircleMap m hm θ)).trans ?_
  have hmem : positiveBoundaryCircleMap m hm θ ∈
      (modelWithCornersEuclideanHalfSpace 2).boundary (PositiveCarrier m hm) :=
    (positiveBoundaryCircleMap_range m hm) ▸ (mem_range_self θ)
  have inj : Function.Injective (positiveBoundaryCircleMap m hm) := by
    intro x y h
    exact positiveBoundaryCircle_injective m hm h
  constructor
  · rintro ⟨w,hw⟩
    have hb : bandSquare m hm p (u,w) ∈
        (modelWithCornersEuclideanHalfSpace 2).boundary (PositiveCarrier m hm) := hw.symm ▸ hmem
    rcases (exact_band_free_width m hm p u hu₀ hu₁ w).1 hb with h | h
    · subst w
      exact Or.inr (inj (hw.symm.trans (nativePhase_point m hm p 1 u).symm))
    · subst w
      exact Or.inl (inj (hw.symm.trans (nativePhase_point m hm p 0 u).symm))
  · rintro (rfl | rfl)
    · exact ⟨nativeSideWidth 0,(nativePhase_point m hm p 0 u).symm⟩
    · exact ⟨nativeSideWidth 1,(nativePhase_point m hm p 1 u).symm⟩
#print axioms nativePhase_point
#print axioms finalized_boundary_exact_phase_fiber
end CT01NativeTwoBoxFiber
