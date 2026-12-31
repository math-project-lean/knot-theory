import KnotHolonomy.Dots.Development.ImmersedCobordism.PuncturedManifolds

/-! # Exact intrinsic boundary behavior of the actual punctured immersion -/
noncomputable section
open Set Function Filter Manifold
open scoped Topology ContDiff Manifold NNReal
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType

/-- The given disk has outer sphere images exactly at its source boundary. -/
theorem map_outerSphere_iff (d : ImmersedDisk K) {q : E2} (hq : q ∈ closedD2) :
    d.map q ∈ Metric.sphere (0 : E4) 1 ↔ q ∈ Metric.sphere (0 : E2) 1 := by
  have hqn : ‖q‖ ≤ 1 := by simpa [closedD2, dist_zero_right] using hq
  constructor
  · intro him
    have hmn : ‖d.map q‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using him
    have hn : ‖q‖ = 1 := by
      by_contra hne
      have hint : q ∈ interiorD2 := by simpa [interiorD2, dist_zero_right] using lt_of_le_of_ne hqn hne
      have := d.interior_mem q hint
      rw [hmn] at this
      exact lt_irrefl _ this
    simpa [Metric.mem_sphere, dist_zero_right] using hn
  · intro hqs
    obtain ⟨z, hz⟩ := exists_circlePoint_of_norm_eq_one q
      (by simpa [Metric.mem_sphere, dist_zero_right] using hqs)
    rw [← hz, d.boundary_eq]
    simp

/-- The new ambient boundary is met exactly at the new source circle, for every
closed-disk preimage, not merely after taking the image set. -/
theorem map_innerSphere_iff (d : ImmersedDisk K) {q : E2} (hq : q ∈ closedD2) :
    d.map q ∈ coordinateSphere (punctureGeometry d).chart (punctureGeometry d).radius ↔
      q ∈ Metric.sphere (punctureGeometry d).center (punctureGeometry d).radius := by
  let g := punctureGeometry d
  constructor
  · rintro ⟨v, hv, heq⟩
    have hvs : v ∈ g.chart.source := g.chart_ball (Metric.sphere_subset_closedBall hv)
    have hinv := (g.isolation q hq (heq ▸ g.chart.map_source hvs)).2
    have hvc : v = sourcePlane (q - g.center) := by rw [← hinv, ← heq, g.chart.left_inv hvs]
    have hnorm : ‖v‖ = g.radius := by simpa [Metric.mem_sphere, dist_zero_right] using hv
    rw [hvc, sourcePlane_norm] at hnorm
    simpa only [Metric.mem_sphere, dist_eq_norm] using hnorm
  · intro hqs
    have hqrange : q ∈ range (innerSource g.center g.radius) := by
      rwa [range_innerSource g.center g.radius_pos]
    obtain ⟨z, rfl⟩ := hqrange
    exact innerEnd_mem_coordinateSphere d g.chart g.plane g.radius_pos z

/-- Exact inverse image of the intrinsic ambient model boundary. -/
theorem puncturedMap_boundary_preimage (d : ImmersedDisk K) :
    puncturedMap d ⁻¹' (𝓡∂ 4).boundary (PuncturedSpace d) = (𝓡∂ 2).boundary (PuncturedSource d) := by
  rw [shell_boundary (punctureGeometry d).chart (punctureGeometry d).smooth
    (punctureGeometry d).smooth_symm (punctureGeometry d).radius_pos
    (punctureGeometry d).chart_ball (punctureGeometry d).target,
    annulus_boundary (punctureGeometry d).center (punctureGeometry d).radius_pos
      (punctureGeometry d).source_ball]
  ext x
  change ((d.map x ∈ Metric.sphere (0 : E4) 1) ∨
    d.map x ∈ coordinateSphere (punctureGeometry d).chart (punctureGeometry d).radius) ↔
      ((x : E2) ∈ Metric.sphere (0 : E2) 1 ∨
        (x : E2) ∈ Metric.sphere (punctureGeometry d).center (punctureGeometry d).radius)
  rw [map_outerSphere_iff d x.property.1, map_innerSphere_iff d x.property.1]

/-- Both intrinsic interior and boundary strata are preserved exactly. -/
theorem puncturedMap_isInteriorPoint_iff (d : ImmersedDisk K) (x : PuncturedSource d) :
    (𝓡∂ 4).IsInteriorPoint (puncturedMap d x) ↔ (𝓡∂ 2).IsInteriorPoint x := by
  rw [ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint,
    ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint]
  exact not_congr (Set.ext_iff.mp (puncturedMap_boundary_preimage d) x)

end KnotHolonomy.Dots.Development.ImmersedCobordism
