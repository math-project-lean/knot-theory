import KnotHolonomy.Dots.Development.ImmersedCobordism.PuncturedMapProperties

/-! # The transverse-collar functions genuinely define the two retained shell sides -/
noncomputable section
open Set Function Filter Manifold
open scoped Topology ContDiff Manifold NNReal
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType

/-- A genuine open neighborhood of the complete outer boundary, excluding the closed inner hole. -/
def outerBoundaryNeighborhood (d : ImmersedDisk K) : Set E4 :=
  ((punctureGeometry d).chart '' Metric.closedBall (0 : E4) (punctureGeometry d).radius)ᶜ

theorem outerBoundaryNeighborhood_isOpen (d : ImmersedDisk K) : IsOpen (outerBoundaryNeighborhood d) :=
  ((isCompact_closedBall (0 : E4) (punctureGeometry d).radius).image
    (punctureGeometry d).smooth.continuous).isClosed.isOpen_compl

theorem outerSphere_mem_neighborhood (d : ImmersedDisk K) (s : UnitS3) :
    (s : E4) ∈ outerBoundaryNeighborhood d := by
  rintro ⟨v, hv, heq⟩
  have h := (punctureGeometry d).target ((punctureGeometry d).chart.map_source ((punctureGeometry d).chart_ball hv))
  rw [heq] at h
  exact Metric.sphere_disjoint_ball.le_bot ⟨s.property, h⟩

/-- Near the outer sphere the actual shell is exactly the nonnegative side of its defining function. -/
theorem outerBoundaryLevel_cut (d : ImmersedDisk K) {y : E4} (hy : y ∈ outerBoundaryNeighborhood d) :
    y ∈ PuncturedSpace d ↔ 0 ≤ outerBoundaryLevel y := by
  have hn : y ∉ coordinateBall (punctureGeometry d).chart (punctureGeometry d).radius := by
    rintro ⟨v, hv, heq⟩
    exact hy ⟨v, Metric.ball_subset_closedBall hv, heq⟩
  change (dist y 0 ≤ 1 ∧ y ∉ coordinateBall (punctureGeometry d).chart (punctureGeometry d).radius) ↔
    0 ≤ 1 - ‖y‖ ^ 2
  rw [dist_zero_right]
  constructor
  · intro h
    nlinarith [h.1, norm_nonneg y]
  · intro h
    exact ⟨by nlinarith [norm_nonneg y], hn⟩

/-- Near the inner sphere the actual shell is exactly the nonnegative side of its defining function. -/
theorem innerBoundaryLevel_cut (d : ImmersedDisk K) {y : E4} (hy : y ∈ (punctureGeometry d).chart.target) :
    y ∈ PuncturedSpace d ↔ 0 ≤ innerBoundaryLevel d y := by
  let g := punctureGeometry d
  have hbig : y ∈ Metric.closedBall (0 : E4) 1 := Metric.ball_subset_closedBall (g.target hy)
  change (y ∈ Metric.closedBall (0 : E4) 1 ∧ y ∉ coordinateBall g.chart g.radius) ↔
    0 ≤ ‖g.chart.symm y‖ ^ 2 - g.radius ^ 2
  rw [coordinateBall_mem_iff_inverse g.chart g.chart_ball hy, Metric.mem_ball, dist_zero_right, not_lt]
  constructor
  · intro h
    nlinarith [h.2, g.radius_pos, norm_nonneg (g.chart.symm y)]
  · intro h
    exact ⟨hbig, by nlinarith [g.radius_pos, norm_nonneg (g.chart.symm y)]⟩

theorem outerBoundaryLevel_on_knot (d : ImmersedDisk K) (z : Circle) :
    outerBoundaryLevel (d.map (circlePoint z)) = 0 := by
  simp [outerBoundaryLevel, d.boundary_eq]

theorem innerBoundaryLevel_on_unknot (d : ImmersedDisk K) (z : Circle) :
    innerBoundaryLevel d (innerEnd d (punctureGeometry d).center (punctureGeometry d).radius z) = 0 := by
  rw [innerBoundaryLevel, innerEnd_inverse_coordinates d (punctureGeometry d).chart
    (punctureGeometry d).plane (punctureGeometry d).radius_pos (punctureGeometry d).chart_ball,
    norm_smul, ambientKnot_norm, mul_one, Real.norm_eq_abs, abs_of_pos (punctureGeometry d).radius_pos, sub_self]

/-- A compact smooth differential immersion, exact boundary behavior, and the
proved nonzero transverse derivatives along actual retained source collars. -/
theorem actual_punctured_immersion (d : ImmersedDisk K) :
    ContMDiff (𝓡∂ 2) (𝓡∂ 4) ∞ (puncturedMap d) ∧
    (∀ x : PuncturedSource d, IsDiffImmersionAt (𝓡∂ 2) (𝓡∂ 4) (puncturedMap d) x) ∧
    IsProperMap (puncturedMap d) ∧
    puncturedMap d ⁻¹' (𝓡∂ 4).boundary (PuncturedSpace d) = (𝓡∂ 2).boundary (PuncturedSource d) ∧
    (∀ z : Circle, HasDerivAt (fun t : ℝ => outerBoundaryLevel (d.map ((1 - t) • circlePoint z))) 2 0) ∧
    (∀ z : Circle, HasDerivAt (fun t : ℝ => innerBoundaryLevel d
      (d.map (innerSource (punctureGeometry d).center ((punctureGeometry d).radius + t) z)))
      (2 * (punctureGeometry d).radius) 0) ∧
    2 * (punctureGeometry d).radius ≠ 0 :=
  ⟨puncturedMap_smooth d, puncturedMap_isDiffImmersionAt d, puncturedMap_isProperMap d,
    puncturedMap_boundary_preimage d, outer_collar_transverse d, inner_collar_transverse d,
    inner_collar_transverse_ne_zero d⟩

end KnotHolonomy.Dots.Development.ImmersedCobordism
