import CT01NativeMidEdgeSign
open Set
open KnotHolonomy.Geometry.SeifertPositiveSurfaceSpine
open KnotHolonomy.Topology.FiniteMultigraphRealization
open KnotHolonomy.Family.DoubleTwistSeifertPositiveBandSurface
namespace CT01NativeMidEdgeFiber
/-- Whole original F retract fibre, subject only to the genuine quotient
edge-coordinate separation readback. No smoothing or boundary facts used. -/
theorem native_retract_fiber_at_band_clock (m : ℕ) (hm : 0 < m) (p : Fin 2)
    (u : unitInterval)
    (hbase : graphBase ≠ edgeMap source target p u)
    (hedge : ∀ j s, edgeMap source target j s = edgeMap source target p u → j=p ∧ s=u) :
    ∀ x : PositiveCarrier m hm,
      surfaceRho m hm x = edgeMap source target p u ↔
      ∃ w : Width, bandSquare m hm p (u,w) = x := by
  intro x
  constructor
  · intro hx
    obtain ⟨q,rfl⟩ := surfacePresentation_surjective m hm x
    cases q with
    | inl b =>
      change surfaceRho m hm (bowlInclusion m hm b) = _ at hx
      exact (hbase ((surfaceRho_bowl m hm b).symm.trans hx)).elim
    | inr b =>
      rcases b with ⟨j,z⟩
      change surfaceRho m hm (bandSquare m hm j z) = _ at hx
      obtain ⟨rfl,hs⟩ := hedge j z.1 ((surfaceRho_band m hm j z).symm.trans hx)
      cases z with
      | mk s w =>
        change s = u at hs
        subst s
        exact ⟨w,rfl⟩
  · rintro ⟨w,rfl⟩
    exact surfaceRho_band m hm p (u,w)
#print axioms native_retract_fiber_at_band_clock
end CT01NativeMidEdgeFiber
