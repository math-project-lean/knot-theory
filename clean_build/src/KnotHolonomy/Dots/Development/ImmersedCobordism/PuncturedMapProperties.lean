import KnotHolonomy.Dots.Development.ImmersedCobordism.CollarTransversality
import KnotHolonomy.Dots.Development.ImmersedCobordism.HalfspaceOrientation
import Mathlib.Topology.Maps.Proper.Basic

/-! # Compactness, complete boundary parametrizations, and actual retained collars -/
noncomputable section
open Set Function Filter Manifold
open scoped Topology ContDiff Manifold NNReal
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType

instance puncturedSource_compactSpace (d : ImmersedDisk K) : CompactSpace (PuncturedSource d) :=
  isCompact_iff_compactSpace.mp (puncturedDomain_isCompact (punctureGeometry d).center (punctureGeometry d).radius)

instance puncturedSpace_compactSpace (d : ImmersedDisk K) : CompactSpace (PuncturedSpace d) :=
  isCompact_iff_compactSpace.mp (ambientPuncturedBall_isCompact (punctureGeometry d).chart (punctureGeometry d).chart_ball)

theorem puncturedMap_isProperMap (d : ImmersedDisk K) : IsProperMap (puncturedMap d) :=
  (puncturedMap_smooth d).continuous.isProperMap

/-- The two actual source-circle maps cover the entire intrinsic boundary. -/
theorem source_boundary_parametrizations (d : ImmersedDisk K) :
    range (outerSourceCircle d) ∪ range (innerSourceCircle d) = (𝓡∂ 2).boundary (PuncturedSource d) := by
  rw [annulus_boundary (punctureGeometry d).center (punctureGeometry d).radius_pos (punctureGeometry d).source_ball]
  ext x
  constructor
  · rintro (⟨z, rfl⟩ | ⟨z, rfl⟩)
    · left
      simp [outerSourceCircle]
    · right
      exact innerSource_dist (punctureGeometry d).center (punctureGeometry d).radius_pos z
  · rintro (hout | hin)
    · obtain ⟨z, hz⟩ := exists_circlePoint_of_norm_eq_one (x : E2)
        (by simpa [Metric.mem_sphere, dist_zero_right] using hout)
      exact Or.inl ⟨z, Subtype.ext hz⟩
    · have hrange : (x : E2) ∈ range (innerSource (punctureGeometry d).center (punctureGeometry d).radius) := by
        rwa [range_innerSource (punctureGeometry d).center (punctureGeometry d).radius_pos]
      obtain ⟨z, hz⟩ := hrange
      exact Or.inr ⟨z, Subtype.ext hz⟩

/-- The two actual sphere maps cover the entire intrinsic ambient boundary. -/
theorem space_boundary_parametrizations (d : ImmersedDisk K) :
    range (outerSphereMap d) ∪ range (innerSphereMap d) = (𝓡∂ 4).boundary (PuncturedSpace d) := by
  rw [shell_boundary (punctureGeometry d).chart (punctureGeometry d).smooth (punctureGeometry d).smooth_symm
    (punctureGeometry d).radius_pos (punctureGeometry d).chart_ball (punctureGeometry d).target]
  ext x
  constructor
  · rintro (⟨s, rfl⟩ | ⟨s, rfl⟩)
    · exact Or.inl s.property
    · right
      rw [← range_coordinateSphereParameter (punctureGeometry d).chart (punctureGeometry d).radius_pos
        (punctureGeometry d).chart_ball]
      exact ⟨s, rfl⟩
  · rintro (hout | hin)
    · exact Or.inl ⟨⟨x, hout⟩, Subtype.ext rfl⟩
    · rw [← range_coordinateSphereParameter (punctureGeometry d).chart (punctureGeometry d).radius_pos
        (punctureGeometry d).chart_ball] at hin
      obtain ⟨s, hs⟩ := hin
      exact Or.inr ⟨s, Subtype.ext hs⟩

/-- Positive outer radial time is an actual path in the retained source annulus. -/
theorem exists_retained_outer_collar (d : ImmersedDisk K) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ Icc 0 δ, ∀ z : Circle,
      (1 - t) • circlePoint z ∈ PuncturedSource d ∧
      d.map ((1 - t) • circlePoint z) = (1 - t) • ambientKnot K z := by
  obtain ⟨δ, hδ, _, _, hcollar⟩ := exists_surviving_outer_collar d (punctureGeometry d).margin
  refine ⟨δ, hδ, ?_⟩
  intro t ht z
  exact hcollar (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩ z

/-- Positive inner radial time is an actual path in the retained source annulus. -/
theorem exists_retained_inner_collar (d : ImmersedDisk K) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ Icc 0 δ, ∀ z : Circle,
      innerSource (punctureGeometry d).center ((punctureGeometry d).radius + t) z ∈ PuncturedSource d := by
  let g := punctureGeometry d
  let δ := (1 - (‖g.center‖ + g.radius)) / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith [g.margin]
  refine ⟨δ, hδ, ?_⟩
  intro t ht z
  have hrt : 0 < g.radius + t := by linarith [g.radius_pos, ht.1]
  have hdist := innerSource_dist g.center hrt z
  have hnorm : ‖innerSource g.center (g.radius + t) z‖ < 1 := by
    have htri := norm_add_le g.center ((g.radius + t) • circlePoint z)
    have hscale : ‖(g.radius + t) • circlePoint z‖ = g.radius + t := by simp [norm_smul, abs_of_pos hrt]
    rw [hscale] at htri
    change ‖g.center + (g.radius + t) • circlePoint z‖ < 1
    dsimp [δ] at ht
    linarith [g.margin, ht.2]
  refine ⟨?_, ?_⟩
  · exact interiorD2_subset_closedD2 (by simpa [interiorD2, dist_zero_right] using hnorm)
  · change ¬ dist (innerSource g.center (g.radius + t) z) g.center < g.radius
    rw [hdist]
    linarith [ht.1]

/-- The actual positive/negative/total counts remain the literal frozen-disk counts
for this chosen smooth punctured construction. -/
theorem punctured_signed_counts (d : ImmersedDisk K) :
    (puncturedPositiveDoubleImages d (punctureGeometry d).center (punctureGeometry d).radius).ncard = positiveDoublePointCount d ∧
    (puncturedNegativeDoubleImages d (punctureGeometry d).center (punctureGeometry d).radius).ncard = negativeDoublePointCount d ∧
    (puncturedDoubleImages d (punctureGeometry d).center (punctureGeometry d).radius).ncard = totalDoublePointCount d :=
  ⟨punctured_positive_count_eq d (punctureGeometry d).clean,
    punctured_negative_count_eq d (punctureGeometry d).clean,
    punctured_total_count_eq d (punctureGeometry d).clean⟩

end KnotHolonomy.Dots.Development.ImmersedCobordism
