import KnotHolonomy.Dots.Development.ImmersedCobordism.GlobalBlowupCompactness
import KnotHolonomy.Dots.Development.ImmersedCobordism.GlobalBlowupFibers

/-! # Actual point lifting and surjectivity of the compact quotient blowdown -/
noncomputable section
open Set Function Filter Manifold Topology
open scoped Topology ContDiff Manifold NNReal ComplexConjugate
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.SharedGeometry

/-- Lift every actual site-coordinate point, including the center, to the quotient. -/
theorem exists_global_point_above_site_coordinate (d : ImmersedDisk K) (y : ActualDoublePoint d)
    (w : E4) (hw : ‖w‖ < (disjointDoublePointSites d y).radius) :
    ∃ p : GlobalBlowup d, globalBlowdown d p = (disjointDoublePointSites d y).chart w := by
  by_cases hw0 : w = 0
  · subst w
    exact ⟨globalExceptionalMap d y (northSphere 0), by simp⟩
  · let s := disjointDoublePointSites d y
    let v := siteNormalizer s w
    have hv0 : v ≠ 0 := fun h => hw0 ((siteNormalizer s).map_eq_zero_iff.mp h)
    have hd : realBlowdown (realBlowdownInverse v) = v := realBlowdown_inverse v hv0
    have hx : realBlowdownInverse v ∈ globalLocalOpen d y := by
      change ‖realBlowdown (realBlowdownInverse v)‖ < _
      rw [hd]
      change ‖siteNormalizer s w‖ < _
      simpa only [siteNormalizer_norm] using hw
    refine ⟨globalLocalInclusion d ⟨y, ⟨realBlowdownInverse v, hx⟩⟩, ?_⟩
    change normalizedSiteChart s (realBlowdown (realBlowdownInverse v)) = s.chart w
    rw [hd, normalizedSiteChart_apply]
    change s.chart (siteNormalizer s (siteNormalizer s w)) = s.chart w
    rw [siteNormalizer_involutive]

/-- Every point of the original actual shell has a proved preimage. -/
theorem globalBlowdownToShell_surjective (d : ImmersedDisk K) : Surjective (globalBlowdownToShell d) := by
  intro q
  by_cases hq : (q : E4) ∈ ⋃ y : ActualDoublePoint d, gluingInnerClosed d y
  · obtain ⟨y, hy⟩ := mem_iUnion.mp hq
    obtain ⟨w, hw, he⟩ := hy
    have hn : ‖w‖ < (disjointDoublePointSites d y).radius := by
      have hn : ‖w‖ ≤ gluingInnerRadius d y := by simpa only [Metric.mem_closedBall, dist_zero_right] using hw
      exact hn.trans_lt ((gluing_radii_order d y).2.1.trans (gluing_radii_order d y).2.2)
    obtain ⟨p, hp⟩ := exists_global_point_above_site_coordinate d y w hn
    exact ⟨p, Subtype.ext (hp.trans he)⟩
  · exact ⟨globalExteriorInclusion d ⟨q, hq⟩, rfl⟩

theorem globalBlowdown_range (d : ImmersedDisk K) : range (globalBlowdown d) = PuncturedSpace d := by
  apply Subset.antisymm
  · rintro p ⟨x, rfl⟩
    exact globalBlowdown_mem_shell d x
  · intro p hp
    obtain ⟨x, hx⟩ := globalBlowdownToShell_surjective d ⟨p, hp⟩
    exact ⟨x, congrArg Subtype.val hx⟩

end KnotHolonomy.Dots.Development.ImmersedCobordism
