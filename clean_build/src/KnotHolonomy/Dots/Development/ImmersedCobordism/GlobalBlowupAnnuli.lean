import KnotHolonomy.Dots.Development.ImmersedCobordism.GlobalBlowupPieces

/-! # Exact physical annulus domains of the global attachments -/
noncomputable section
open Set Function Filter Manifold Topology
open scoped Topology ContDiff Manifold NNReal ComplexConjugate
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.SharedGeometry

theorem globalLocalMap_mem_own_closedBall_iff (d : ImmersedDisk K) (y : ActualDoublePoint d)
    (x : globalLocalOpen d y) (r : ℝ) (hr : r ≤ (disjointDoublePointSites d y).radius) :
    globalLocalMap d ⟨y, x⟩ ∈ (disjointDoublePointSites d y).chart '' Metric.closedBall (0 : E4) r ↔
      ‖realBlowdown x.val‖ ≤ r := by
  rw [← normalizedSiteChart_image_closedBall]
  constructor
  · rintro ⟨v, hv, he⟩
    have hvs := normalizedSiteChart_closedBall_source (disjointDoublePointSites d y)
      ((Metric.closedBall_subset_closedBall hr) hv)
    have hve : v = realBlowdown x.val := (normalizedSiteChart (disjointDoublePointSites d y)).injOn hvs
      (globalLocal_real_mem_chart d y x) he
    subst v
    simpa [Metric.mem_closedBall, dist_zero_right] using hv
  · intro h
    exact ⟨realBlowdown x.val, by simpa [Metric.mem_closedBall, dist_zero_right] using h, rfl⟩

theorem globalLocalMap_mem_own_ball_iff (d : ImmersedDisk K) (y : ActualDoublePoint d)
    (x : globalLocalOpen d y) (r : ℝ) (hr : r ≤ (disjointDoublePointSites d y).radius) :
    globalLocalMap d ⟨y, x⟩ ∈ coordinateBall (disjointDoublePointSites d y).chart r ↔
      ‖realBlowdown x.val‖ < r := by
  rw [← normalizedSiteChart_coordinateBall]
  constructor
  · rintro ⟨v, hv, he⟩
    have hvs := normalizedSiteChart_closedBall_source (disjointDoublePointSites d y)
      ((Metric.closedBall_subset_closedBall hr) (Metric.ball_subset_closedBall hv))
    have hve : v = realBlowdown x.val := (normalizedSiteChart (disjointDoublePointSites d y)).injOn hvs
      (globalLocal_real_mem_chart d y x) he
    subst v
    simpa [Metric.mem_ball, dist_zero_right] using hv
  · intro h
    exact ⟨realBlowdown x.val, by simpa [Metric.mem_ball, dist_zero_right] using h, rfl⟩

/-- The actual local-to-exterior overlap is precisely the open physical annulus. -/
theorem globalLocalShell_mem_exterior_iff (d : ImmersedDisk K) (y : ActualDoublePoint d)
    (x : globalLocalOpen d y) :
    globalLocalMap d ⟨y, x⟩ ∉ ⋃ j : ActualDoublePoint d, gluingInnerClosed d j ↔
      gluingInnerRadius d y < ‖realBlowdown x.val‖ := by
  have hr := ((gluing_radii_order d y).2.1.trans (gluing_radii_order d y).2.2).le
  constructor
  · intro h
    apply lt_of_not_ge
    intro hn
    apply h
    exact mem_iUnion.mpr ⟨y, (globalLocalMap_mem_own_closedBall_iff d y x _ hr).mpr hn⟩
  · intro h hjj
    obtain ⟨j, hj⟩ := mem_iUnion.mp hjj
    by_cases he : y = j
    · subst j
      exact (not_le_of_gt h) ((globalLocalMap_mem_own_closedBall_iff d y x _ hr).mp hj)
    · exact Set.disjoint_left.mp (disjointDoublePointSites_pairwise d he)
        (globalLocalMap_mem_outer d ⟨y, x⟩) (gluingInnerClosed_subset_outer d j hj)

end KnotHolonomy.Dots.Development.ImmersedCobordism
