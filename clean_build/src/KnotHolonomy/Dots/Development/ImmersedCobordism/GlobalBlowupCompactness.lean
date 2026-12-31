import KnotHolonomy.Dots.Development.ImmersedCobordism.GlobalBlowupCompactPieces

/-! # Compactness of the actual quotient and properness of its actual blowdown -/
noncomputable section
open Set Function Filter Manifold Topology
open scoped Topology ContDiff Manifold NNReal ComplexConjugate
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.SharedGeometry

/-- An exterior point in a middle site is represented in that compact local cut.
The explicit center exclusion is used before applying the nonzero inverse. -/
theorem globalExterior_in_middle_local_image (d : ImmersedDisk K) (q : globalExteriorOpen d)
    (y : ActualDoublePoint d) (hq : (q.val : E4) ∈ gluingMiddleOpen d y) :
    globalExteriorInclusion d q ∈ range (globalCompactLocalInclusion d y) := by
  obtain ⟨w, hw, he⟩ := hq
  let s := disjointDoublePointSites d y
  have hw0 : w ≠ 0 := by
    intro hz
    subst w
    apply globalExterior_ne_center d q y
    exact he.symm.trans s.chart_zero
  let v := siteNormalizer s w
  have hv0 : v ≠ 0 := by
    intro hv
    exact hw0 ((siteNormalizer s).map_eq_zero_iff.mp hv)
  let z := realBlowdownInverse v
  have hzd : realBlowdown z = v := realBlowdown_inverse v hv0
  have hzn : ‖realBlowdown z‖ < gluingMiddleRadius d y := by
    rw [hzd]
    change ‖siteNormalizer s w‖ < _
    rw [siteNormalizer_norm]
    simpa [Metric.mem_ball, dist_zero_right] using hw
  have hz : z ∈ localBlowupClosedBall (gluingMiddleRadius d y) := by
    simpa [localBlowupClosedBall, Metric.mem_closedBall, dist_zero_right] using hzn.le
  let x : localBlowupClosedBall (gluingMiddleRadius d y) := ⟨z, hz⟩
  refine ⟨x, ?_⟩
  apply ((globalExterior_local_eq_iff d q ⟨y, globalCompactLocalPoint d y x⟩).mpr ?_).symm
  change (q.val : E4) = normalizedSiteChart s (realBlowdown z)
  rw [hzd, normalizedSiteChart_apply]
  change (q.val : E4) = s.chart (siteNormalizer s (siteNormalizer s w))
  rw [siteNormalizer_involutive]
  exact he.symm

/-- A finite collection of actual compact subsets covers the open-piece quotient. -/
theorem globalBlowup_compact_cover (d : ImmersedDisk K) :
    range (globalCompactExteriorInclusion d) ∪
      (⋃ y : ActualDoublePoint d, range (globalCompactLocalInclusion d y)) = univ := by
  apply Set.eq_univ_iff_forall.mpr
  intro z
  obtain ⟨a, rfl⟩ := globalBlowupQuotient_surjective d z
  cases a with
  | inl q =>
    by_cases hq : (q.val : E4) ∈ ⋃ y : ActualDoublePoint d, gluingMiddleOpen d y
    · obtain ⟨y, hy⟩ := mem_iUnion.mp hq
      exact Or.inr (mem_iUnion.mpr ⟨y, globalExterior_in_middle_local_image d q y hy⟩)
    · exact Or.inl ⟨⟨q.val, q.val.property, hq⟩, rfl⟩
  | inr a =>
    obtain ⟨y, x⟩ := a
    by_cases hx : ‖realBlowdown x.val‖ ≤ gluingMiddleRadius d y
    · have hh : x.val ∈ localBlowupClosedBall (gluingMiddleRadius d y) := by
        simpa [localBlowupClosedBall, Metric.mem_closedBall, dist_zero_right] using hx
      exact Or.inr (mem_iUnion.mpr ⟨y, ⟨⟨x.val, hh⟩, rfl⟩⟩)
    · have hh := globalLocalMap_mem_compactExterior d y x (lt_of_not_ge hx)
      refine Or.inl ⟨⟨globalLocalMap d ⟨y, x⟩, hh⟩, ?_⟩
      exact (globalExterior_local_eq_iff d (globalCompactExteriorPoint d ⟨globalLocalMap d ⟨y, x⟩, hh⟩) ⟨y, x⟩).mpr rfl

instance globalBlowup_compactSpace (d : ImmersedDisk K) : CompactSpace (GlobalBlowup d) := by
  apply isCompact_univ_iff.mp
  rw [← globalBlowup_compact_cover]
  exact (globalCompactExterior_range_isCompact d).union (isCompact_iUnion (globalCompactLocal_range_isCompact d))

theorem globalBlowdown_isProperMap (d : ImmersedDisk K) : IsProperMap (globalBlowdown d) :=
  (globalBlowdown_continuous d).isProperMap

theorem globalBlowdownToShell_isProperMap (d : ImmersedDisk K) : IsProperMap (globalBlowdownToShell d) :=
  (globalBlowdownToShell_continuous d).isProperMap

end KnotHolonomy.Dots.Development.ImmersedCobordism
