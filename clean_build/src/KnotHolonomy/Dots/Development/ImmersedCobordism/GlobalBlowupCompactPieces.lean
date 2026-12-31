import KnotHolonomy.Dots.Development.ImmersedCobordism.GlobalBlowdown

/-! # Actual compact subsets covering the open-piece quotient

The local closed cuts are only used as compact subsets of open pieces. No
unproved manifold-with-boundary structure on a bounded local cut is assumed.
-/
noncomputable section
open Set Function Filter Manifold Topology
open scoped Topology ContDiff Manifold NNReal ComplexConjugate
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.SharedGeometry

def gluingMiddleOpen (d : ImmersedDisk K) (y : ActualDoublePoint d) : Set E4 :=
  coordinateBall (disjointDoublePointSites d y).chart (gluingMiddleRadius d y)

theorem gluingMiddleOpen_isOpen (d : ImmersedDisk K) (y : ActualDoublePoint d) : IsOpen (gluingMiddleOpen d y) :=
  coordinateBall_isOpen _ ((Metric.closedBall_subset_closedBall (gluing_radii_order d y).2.2.le).trans
    (disjointDoublePointSites d y).closedBall_source)

theorem gluingMiddleOpen_subset_outer (d : ImmersedDisk K) (y : ActualDoublePoint d) :
    gluingMiddleOpen d y ⊆ (disjointDoublePointSites d y).ambientClosed :=
  image_mono (Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall (gluing_radii_order d y).2.2.le))

theorem gluingInnerClosed_subset_middle (d : ImmersedDisk K) (y : ActualDoublePoint d) :
    gluingInnerClosed d y ⊆ gluingMiddleOpen d y := by
  rintro v ⟨w, hw, rfl⟩
  refine ⟨w, ?_, rfl⟩
  have hh : ‖w‖ ≤ gluingInnerRadius d y := by simpa [Metric.mem_closedBall, dist_zero_right] using hw
  simpa [Metric.mem_ball, dist_zero_right] using hh.trans_lt (gluing_radii_order d y).2.1

def globalCompactExterior (d : ImmersedDisk K) : Set E4 :=
  PuncturedSpace d \ ⋃ y : ActualDoublePoint d, gluingMiddleOpen d y

theorem globalCompactExterior_isCompact (d : ImmersedDisk K) : IsCompact (globalCompactExterior d) :=
  (ambientPuncturedBall_isCompact _ (punctureGeometry d).chart_ball).diff
    (isOpen_iUnion (gluingMiddleOpen_isOpen d))

theorem globalCompactExterior_avoids_inner (d : ImmersedDisk K) (q : globalCompactExterior d) :
    q.val ∉ ⋃ y : ActualDoublePoint d, gluingInnerClosed d y := by
  intro h
  obtain ⟨y, hy⟩ := mem_iUnion.mp h
  exact q.property.2 (mem_iUnion.mpr ⟨y, gluingInnerClosed_subset_middle d y hy⟩)

def globalCompactExteriorPoint (d : ImmersedDisk K) (q : globalCompactExterior d) : globalExteriorOpen d :=
  ⟨⟨q.val, q.property.1⟩, globalCompactExterior_avoids_inner d q⟩

def globalCompactExteriorInclusion (d : ImmersedDisk K) : globalCompactExterior d → GlobalBlowup d :=
  fun q => globalExteriorInclusion d (globalCompactExteriorPoint d q)

theorem globalCompactExteriorInclusion_continuous (d : ImmersedDisk K) : Continuous (globalCompactExteriorInclusion d) :=
  (globalExteriorInclusion_isOpenEmbedding d).continuous.comp
    ((continuous_subtype_val.subtype_mk _).subtype_mk _)

theorem globalCompactExterior_range_isCompact (d : ImmersedDisk K) :
    IsCompact (range (globalCompactExteriorInclusion d)) := by
  let : CompactSpace (globalCompactExterior d) := isCompact_iff_compactSpace.mp (globalCompactExterior_isCompact d)
  exact isCompact_range (globalCompactExteriorInclusion_continuous d)

def globalCompactLocalPoint (d : ImmersedDisk K) (y : ActualDoublePoint d)
    (x : localBlowupClosedBall (gluingMiddleRadius d y)) : globalLocalOpen d y :=
  ⟨x.val, by
    have hx : ‖realBlowdown x.val‖ ≤ gluingMiddleRadius d y := by
      have hh : realBlowdown x.val ∈ Metric.closedBall (0 : E4) (gluingMiddleRadius d y) := x.property
      simpa only [Metric.mem_closedBall, dist_zero_right] using hh
    exact hx.trans_lt (gluing_radii_order d y).2.2⟩

def globalCompactLocalInclusion (d : ImmersedDisk K) (y : ActualDoublePoint d) :
    localBlowupClosedBall (gluingMiddleRadius d y) → GlobalBlowup d :=
  fun x => globalLocalInclusion d ⟨y, globalCompactLocalPoint d y x⟩

theorem globalCompactLocalInclusion_continuous (d : ImmersedDisk K) (y : ActualDoublePoint d) :
    Continuous (globalCompactLocalInclusion d y) :=
  (globalLocalInclusion_isOpenEmbedding d).continuous.comp
    (continuous_sigmaMk.comp (continuous_subtype_val.subtype_mk _))

theorem globalCompactLocal_range_isCompact (d : ImmersedDisk K) (y : ActualDoublePoint d) :
    IsCompact (range (globalCompactLocalInclusion d y)) := by
  let : CompactSpace (localBlowupClosedBall (gluingMiddleRadius d y)) :=
    isCompact_iff_compactSpace.mp (localBlowupClosedBall_isCompact _)
  exact isCompact_range (globalCompactLocalInclusion_continuous d y)

/-- A local point outside the middle cut maps into the actual compact old exterior. -/
theorem globalLocalMap_mem_compactExterior (d : ImmersedDisk K) (y : ActualDoublePoint d)
    (x : globalLocalOpen d y) (hx : gluingMiddleRadius d y < ‖realBlowdown x.val‖) :
    globalLocalMap d ⟨y, x⟩ ∈ globalCompactExterior d := by
  refine ⟨interior_subset (globalLocalMap_mem_shell_interior d ⟨y, x⟩), ?_⟩
  intro h
  obtain ⟨j, hj⟩ := mem_iUnion.mp h
  by_cases he : y = j
  · subst j
    have hh := (globalLocalMap_mem_own_ball_iff d y x _ (gluing_radii_order d y).2.2.le).mp hj
    linarith
  · exact Set.disjoint_left.mp (disjointDoublePointSites_pairwise d he)
      (globalLocalMap_mem_outer d ⟨y, x⟩) (gluingMiddleOpen_subset_outer d j hj)

end KnotHolonomy.Dots.Development.ImmersedCobordism
