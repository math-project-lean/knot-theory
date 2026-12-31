import KnotHolonomy.Dots.Development.ImmersedCobordism.GlobalBlowdown

/-! # Exact exceptional fibers of the actual quotient blowdown -/
noncomputable section
open Set Function Filter Manifold Topology
open scoped Topology ContDiff Manifold NNReal ComplexConjugate
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.SharedGeometry

theorem globalLocal_center_index (d : ImmersedDisk K) (x : GlobalLocalPieces d) (y : ActualDoublePoint d)
    (h : globalLocalMap d x = y.val) : x.1 = y := by
  by_contra hn
  apply Set.disjoint_left.mp (disjointDoublePointSites_pairwise d hn) (globalLocalMap_mem_outer d x)
  rw [h]
  exact gluingInnerClosed_subset_outer d y (center_mem_gluingInnerClosed d y)

theorem globalLocal_at_center (d : ImmersedDisk K) (y : ActualDoublePoint d) (x : globalLocalOpen d y)
    (h : globalLocalMap d ⟨y, x⟩ = y.val) :
    x.val = exceptionalPoint (localBlowupSphere x.val) := by
  let s := disjointDoublePointSites d y
  have hz : (0 : E4) ∈ (normalizedSiteChart s).source :=
    normalizedSiteChart_closedBall_source s (Metric.mem_closedBall_self s.radius_pos.le)
  have hc : normalizedSiteChart s (realBlowdown x.val) = normalizedSiteChart s 0 :=
    h.trans (normalizedSiteChart_zero s).symm
  have hr : realBlowdown x.val = 0 :=
    (normalizedSiteChart s).injOn (globalLocal_real_mem_chart d y x) hz hc
  have hl : localBlowdown x.val = 0 := by
    apply complexFour.injective
    simpa only [realBlowdown, map_zero] using hr
  apply Subtype.ext
  exact Prod.ext hl rfl

/-- The preimage of each original center is exactly its own retained embedded round sphere. -/
theorem globalBlowdown_center_fiber (d : ImmersedDisk K) (y : ActualDoublePoint d) :
    {x : GlobalBlowup d | globalBlowdown d x = y.val} = range (globalExceptionalMap d y) := by
  ext x
  constructor
  · intro hx
    obtain ⟨a, rfl⟩ := globalBlowupQuotient_surjective d x
    cases a with
    | inl q => exact (globalExterior_ne_center d q y hx).elim
    | inr a =>
      obtain ⟨i, z⟩ := a
      have hi : i = y := globalLocal_center_index d ⟨i, z⟩ y hx
      subst i
      have hz := globalLocal_at_center d y z hx
      refine ⟨localBlowupSphere z.val, ?_⟩
      exact congrArg (fun w : globalLocalOpen d y => globalLocalInclusion d ⟨y, w⟩)
        (Subtype.ext hz.symm)
  · rintro ⟨s, rfl⟩
    exact globalBlowdown_exceptional d y s

/-- The literal old boundary lies in the unchanged exterior piece. -/
theorem old_ambient_frontier_mem_exterior (d : ImmersedDisk K) {p : E4}
    (hp : p ∈ frontier (PuncturedSpace d)) :
    p ∉ ⋃ y : ActualDoublePoint d, gluingInnerClosed d y := by
  intro h
  obtain ⟨y, hy⟩ := mem_iUnion.mp h
  exact hp.2 ((disjointDoublePointSites d y).ambientClosed_subset_interior
    (gluingInnerClosed_subset_outer d y hy))

/-- This is a literal boundary-point inclusion; an intrinsic global boundary theorem awaits the atlas. -/
def globalOldBoundaryPoint (d : ImmersedDisk K) (p : frontier (PuncturedSpace d)) : globalExteriorOpen d :=
  ⟨⟨p.val, (ambientPuncturedBall_isCompact _ (punctureGeometry d).chart_ball).isClosed.frontier_subset p.property⟩,
    old_ambient_frontier_mem_exterior d p.property⟩

@[simp] theorem globalBlowdown_old_boundary (d : ImmersedDisk K) (p : frontier (PuncturedSpace d)) :
    globalBlowdown d (globalExteriorInclusion d (globalOldBoundaryPoint d p)) = p.val := rfl

end KnotHolonomy.Dots.Development.ImmersedCobordism
