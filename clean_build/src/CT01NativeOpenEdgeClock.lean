import CT01NativeMidEdgeFiber
open Set
open KnotHolonomy.Geometry.SeifertPositiveSurfaceSpine
open KnotHolonomy.Topology.FiniteMultigraphRealization
open KnotHolonomy.Family.DoubleTwistSeifertPositiveBandSurface
open KnotHolonomy.Family.DoubleTwistSeifertBandLocalGeometry
open KnotHolonomy.Family.DoubleTwistLayout
open KnotHolonomy.Family.DoubleTwistCrossingIndex
namespace CT01NativeOpenEdgeClock
#print BandOffAxis
#print bandSquare
#print positiveAtlasPoint
#print Width
#print physicalBoxTraversal
#print traversalClock
#print boxOrientation
#print ribbonEdge
#print firstWidthClock
#print lastWidthClock
#print KnotHolonomy.ContractRevision20261109.SourceActualSeifertCap.sourceCapSurface
#check KnotHolonomy.Family.DoubleTwistSeifertPositiveBandSurface.bandOffAxis_intrinsic_boundary_iff
/-- Literal open graph-edge coordinates on the original whole compact surface. -/
theorem native_retract_fiber_at_open_edge (m : ℕ) (hm : 0 < m) (p : Fin 2)
    (u : unitInterval) (hu₀ : 0 < u.val) (hu₁ : u.val < 1) :
    ∀ x : PositiveCarrier m hm,
      surfaceRho m hm x = edgeMap source target p u ↔
      ∃ w : Width, bandSquare m hm p (u,w) = x := by
  let v : InteriorParameter := ⟨u.val,hu₀,hu₁⟩
  have hv : interiorMap source target p v = edgeMap source target p u := rfl
  have hbase : graphBase ≠ edgeMap source target p u := by
    intro h
    have z := (interior_mem_edgeOpen source target p p v).2 rfl
    rw [hv,←h] at z
    exact (vertex_not_mem_edgeOpen source target p (source p)) z
  refine CT01NativeMidEdgeFiber.native_retract_fiber_at_band_clock m hm p u hbase ?_
  intro j s hs
  have hlo : 0 < s.val := by
    rcases s.property.1.lt_or_eq with h | h
    · exact h
    · have e : s = 0 := Subtype.ext h.symm
      subst s
      rw [edgeMap_zero] at hs
      exact (hbase hs).elim
  have hhi : s.val < 1 := by
    rcases s.property.2.lt_or_eq with h | h
    · exact h
    · have e : s = 1 := Subtype.ext h
      subst s
      rw [edgeMap_one] at hs
      exact (hbase hs).elim
  let w : InteriorParameter := ⟨s.val,hlo,hhi⟩
  have hw : interiorMap source target j w = edgeMap source target j s := rfl
  obtain ⟨hj,he⟩ := (interior_eq_iff source target j p w v).mp (hw.trans (hs.trans hv.symm))
  exact ⟨hj,Subtype.ext (congrArg (fun x : InteriorParameter => x.val) he)⟩
#print axioms native_retract_fiber_at_open_edge
#check firstWidthClock_cosine
#check lastWidthClock_cosine
#print attachingAxes
#print attachingAxis
#print KnotHolonomy.Family.DoubleTwistSeifertGenusUpper.actualCore
#check KnotHolonomy.Family.DoubleTwistSeifertCarrierEndTrimming.trimmedBandSource_strict_clock_strip
#print positiveAtlasCenter
#print KnotHolonomy.Family.DoubleTwistSeifertGenusUpper.actualSurface

/-- The two *actual physical strands on each native band* carry opposite
longitudinal parameter signs in the positive raw-circle clock. -/
theorem native_raw_phase_opposite (m : ℕ) (r s : ℝ) :
    (∀ p : Fin 2,
      traversalClock m (physicalBoxTraversal p 0) s - traversalClock m (physicalBoxTraversal p 0) r =
      -(traversalClock m (physicalBoxTraversal p 1) s - traversalClock m (physicalBoxTraversal p 1) r)) ∧
    traversalClock m (physicalBoxTraversal 0 0) s - traversalClock m (physicalBoxTraversal 0 0) r = s-r ∧
    traversalClock m (physicalBoxTraversal 1 0) s - traversalClock m (physicalBoxTraversal 1 0) r = -(s-r) := by
  have s00 : traversalClock m (physicalBoxTraversal 0 0) s - traversalClock m (physicalBoxTraversal 0 0) r = s-r := by
    change (s+1)-(r+1)=s-r
    ring
  have s01 : traversalClock m (physicalBoxTraversal 0 1) s - traversalClock m (physicalBoxTraversal 0 1) r = -(s-r) := by
    change (4*width m+13-s)-(4*width m+13-r)=-(s-r)
    ring
  have s10 : traversalClock m (physicalBoxTraversal 1 0) s - traversalClock m (physicalBoxTraversal 1 0) r = -(s-r) := by
    change (3*width m+9-s)-(3*width m+9-r)=-(s-r)
    ring
  have s11 : traversalClock m (physicalBoxTraversal 1 1) s - traversalClock m (physicalBoxTraversal 1 1) r = s-r := by
    change (5*width m+25+s)-(5*width m+25+r)=s-r
    ring
  refine ⟨?_,s00,s10⟩
  intro p
  fin_cases p
  · change traversalClock m (physicalBoxTraversal 0 0) s - traversalClock m (physicalBoxTraversal 0 0) r =
      -(traversalClock m (physicalBoxTraversal 0 1) s - traversalClock m (physicalBoxTraversal 0 1) r)
    rw [s00,s01,neg_neg]
  · change traversalClock m (physicalBoxTraversal 1 0) s - traversalClock m (physicalBoxTraversal 1 0) r =
      -(traversalClock m (physicalBoxTraversal 1 1) s - traversalClock m (physicalBoxTraversal 1 1) r)
    rw [s10,s11]
#print axioms native_raw_phase_opposite
end CT01NativeOpenEdgeClock
