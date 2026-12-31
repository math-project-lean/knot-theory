import KnotHolonomy.Dots.Development.ImmersedCobordism.LocalEnd

/-!
# Actual topological boundary of the punctured Euclidean source

These are identities of the actual source sets with their inherited topology,
not fields in an assumed manifold-with-boundary structure.
-/
noncomputable section
open Set Function Filter
open scoped Topology ContDiff Manifold NNReal
set_option maxHeartbeats 900000

namespace KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType

/-- The named open annulus is exactly the topological interior of the compact source. -/
theorem interior_puncturedDomain (p : E2) {r : ℝ} (hr : 0 < r) :
    interior (puncturedDomain p r) = puncturedInterior p r := by
  simp only [puncturedDomain, puncturedInterior, sdiff_eq, interior_inter,
    interior_compl, closedD2, interiorD2, interior_closedBall _ one_ne_zero,
    closure_ball _ hr.ne']

/-- The frontier consists exactly of the original unit circle and the new source circle. -/
theorem frontier_puncturedDomain {p : E2} {r : ℝ} (hr : 0 < r)
    (hsub : Metric.closedBall p r ⊆ interiorD2) :
    frontier (puncturedDomain p r) = Metric.sphere (0 : E2) 1 ∪ Metric.sphere p r := by
  rw [(puncturedDomain_isCompact p r).isClosed.frontier_eq, interior_puncturedDomain p hr]
  ext q
  constructor
  · rintro ⟨hq, hn⟩
    have hqn : ‖q‖ ≤ 1 := by simpa [closedD2, dist_zero_right] using hq.1
    have hd : r ≤ dist q p := le_of_not_gt hq.2
    rcases lt_or_eq_of_le hqn with hlt | heq
    · right
      apply le_antisymm _ hd
      by_contra hnot
      exact hn ⟨by simpa [interiorD2, dist_zero_right] using hlt,
        not_le.mpr (lt_of_not_ge hnot)⟩
    · left
      simpa [Metric.mem_sphere, dist_zero_right] using heq
  · rintro (hout | hin)
    · have hqn : ‖q‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hout
      have hnot : q ∉ Metric.closedBall p r := by
        intro hq
        have := hsub hq
        simp [interiorD2, dist_zero_right, hqn] at this
      refine ⟨⟨?_, fun h => hnot (Metric.ball_subset_closedBall h)⟩, ?_⟩
      · simp [closedD2, dist_zero_right, hqn]
      · intro hq
        simpa [interiorD2, dist_zero_right, hqn] using hq.1
    · have hdist : dist q p = r := hin
      have hqint : q ∈ interiorD2 := hsub hdist.le
      exact ⟨⟨interiorD2_subset_closedD2 hqint, not_lt.mpr hdist.ge⟩,
        fun h => h.2 hdist.le⟩

/-- The two actual boundary components are disjoint. -/
theorem boundary_components_disjoint {p : E2} {r : ℝ}
    (hsub : Metric.closedBall p r ⊆ interiorD2) :
    Disjoint (Metric.sphere (0 : E2) 1) (Metric.sphere p r) := by
  apply Set.disjoint_left.mpr
  intro q houter hinner
  have hqn : ‖q‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using houter
  have hint := hsub (le_of_eq hinner)
  simp [interiorD2, dist_zero_right, hqn] at hint

/-- The original knot circle stays in the punctured domain. -/
theorem outer_circle_mem_puncturedDomain {p : E2} {r : ℝ}
    (hsub : Metric.closedBall p r ⊆ interiorD2) (z : Circle) :
    circlePoint z ∈ puncturedDomain p r := by
  refine ⟨circlePoint_mem_closedD2 z, ?_⟩
  intro hz
  have := hsub (Metric.ball_subset_closedBall hz)
  simp [interiorD2, dist_zero_right] at this

/-- The inherited outer boundary map is exactly the fixed knot representative. -/
theorem outer_boundary_image (d : ImmersedDisk K) :
    d.map '' Metric.sphere (0 : E2) 1 = range (ambientKnot K) := by
  ext x
  constructor
  · rintro ⟨q, hq, rfl⟩
    obtain ⟨z, rfl⟩ := exists_circlePoint_of_norm_eq_one q
      (by simpa [Metric.mem_sphere, dist_zero_right] using hq)
    exact ⟨z, (d.boundary_eq z).symm⟩
  · rintro ⟨z, rfl⟩
    exact ⟨circlePoint z, by simp, d.boundary_eq z⟩

/-- The actual image of the source frontier has precisely the two stated parametrizations.
This is a source-frontier statement, not an ambient four-dimensional frontier statement. -/
theorem source_boundary_image (d : ImmersedDisk K) {p : E2} {r : ℝ}
    (hr : 0 < r) (hsub : Metric.closedBall p r ⊆ interiorD2) :
    d.map '' frontier (puncturedDomain p r) =
      range (ambientKnot K) ∪ range (innerEnd d p r) := by
  rw [frontier_puncturedDomain hr hsub, image_union, outer_boundary_image d,
    ← range_innerSource p hr, ← range_comp]
  rfl

/-- The two parametrized image circles are disjoint by their actual ambient norms. -/
theorem image_boundary_components_disjoint (d : ImmersedDisk K) {p : E2} {r : ℝ}
    (hr : 0 < r) (hsub : Metric.closedBall p r ⊆ interiorD2) :
    Disjoint (range (ambientKnot K)) (range (innerEnd d p r)) := by
  apply Set.disjoint_left.mpr
  rintro x ⟨z, rfl⟩ ⟨w, heq⟩
  have hnorm := innerEnd_norm_lt_one d hr hsub w
  rw [heq, ambientKnot_norm] at hnorm
  exact lt_irrefl _ hnorm

end KnotHolonomy.Dots.Development.ImmersedCobordism
