import KnotHolonomy.Dots.Development.ImmersedCobordism.DoublePointNormalForm

/-!
# Internal packaging of the constructed actual two-sheet chart

The constructor below is derived from the preceding actual inverse-chart theorem.
This structure is not an additional assumption on ImmersedDisk and contains no
blow-up, Euler-class, energy or gauge-theoretic conclusions.
-/
noncomputable section
open Set Function Filter Manifold
open scoped Topology ContDiff Manifold NNReal
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType

/-- The index counts actual images once, rather than ordered pairs of sheets. -/
abbrev ActualDoublePoint (d : ImmersedDisk K) := {y : E4 // y ∈ doubleImages d.map}

noncomputable instance actualDoublePointFintype (d : ImmersedDisk K) :
    Fintype (ActualDoublePoint d) := d.finiteDoubleImages.fintype

/-- Actual local data already proved to exist for each literal double image. -/
structure DoublePointSite (d : ImmersedDisk K) (y : ActualDoublePoint d) where
  first : E2
  second : E2
  first_mem : first ∈ interiorD2
  second_mem : second ∈ interiorD2
  distinct : first ≠ second
  first_image : d.map first = y
  second_image : d.map second = y
  chart : OpenPartialHomeomorph E4 E4
  radius : ℝ
  radius_pos : 0 < radius
  chart_eq : ∀ v, chart v = doubleSheetExtension d first second v
  zero_mem : (0 : E4) ∈ chart.source
  smooth : ContDiff ℝ ∞ chart
  smooth_symm : ContDiffOn ℝ ∞ chart.symm chart.target
  closedBall_source : Metric.closedBall (0 : E4) radius ⊆ chart.source
  closed_image_interior : chart '' Metric.closedBall (0 : E4) radius ⊆ interior (PuncturedSpace d)
  first_closed_interior : Metric.closedBall first radius ⊆ interior (PuncturedSource d)
  second_closed_interior : Metric.closedBall second radius ⊆ interior (PuncturedSource d)
  source_balls_disjoint : Disjoint (Metric.closedBall first radius) (Metric.closedBall second radius)
  first_plane : ∀ u, chart (sourcePlane u) = d.map (first + u)
  second_plane : ∀ u, chart (secondPlane u) = d.map (second + u)
  target_double_images : doubleImages d.map ∩ chart.target = {y.val}
  jacobian_center : LinearMap.det (fderiv ℝ chart 0).toLinearMap = doublePointDeterminant d.map first second
  orientation_sign : ∀ v ∈ chart.source,
    (y.val ∈ positiveDoubleImages d.map ↔ 0 < LinearMap.det (fderiv ℝ chart v).toLinearMap) ∧
    (y.val ∈ negativeDoubleImages d.map ↔ LinearMap.det (fderiv ℝ chart v).toLinearMap < 0)
  isolation : ∀ x ∈ closedD2, d.map x ∈ chart.target →
    (sourcePlane (x - first) ∈ chart.source ∧ chart.symm (d.map x) = sourcePlane (x - first)) ∨
    (secondPlane (x - second) ∈ chart.source ∧ chart.symm (d.map x) = secondPlane (x - second))

/-- Every field is supplied by the actual two-sheet inverse-chart construction. -/
theorem nonempty_doublePointSite (d : ImmersedDisk K) (y : ActualDoublePoint d) :
    Nonempty (DoublePointSite d y) := by
  obtain ⟨p, hp, q, hq, hne, hpy, hqy⟩ := y.property
  obtain ⟨e, r, hr, he, h0, hs, hi, hb, him, hpb, hqb, hd, hf, hg, ht, _, hj, hsg, _, _, hiso⟩ :=
    exists_actual_double_point_neighborhood d hp hq hne (hpy.trans hqy.symm)
  refine ⟨⟨p, q, hp, hq, hne, hpy, hqy, e, r, hr, he, h0, hs, hi, hb, him, hpb, hqb,
    hd, hf, hg, ?_, hj, ?_, hiso⟩⟩
  · simpa only [hpy] using ht
  · simpa only [hpy] using hsg

namespace DoublePointSite
variable {d : ImmersedDisk K} {y : ActualDoublePoint d}

@[simp] theorem chart_zero (s : DoublePointSite d y) : s.chart 0 = y.val := by
  simpa only [map_zero, add_zero, s.first_image] using s.first_plane 0

/-- Shrinking the actual coordinate radius changes neither chart nor sheet orientations. -/
def shrink (s : DoublePointSite d y) (r : ℝ) (hr : 0 < r) (hle : r ≤ s.radius) :
    DoublePointSite d y :=
  { s with
    radius := r
    radius_pos := hr
    closedBall_source := (Metric.closedBall_subset_closedBall hle).trans s.closedBall_source
    closed_image_interior := (image_mono (Metric.closedBall_subset_closedBall hle)).trans s.closed_image_interior
    first_closed_interior := (Metric.closedBall_subset_closedBall hle).trans s.first_closed_interior
    second_closed_interior := (Metric.closedBall_subset_closedBall hle).trans s.second_closed_interior
    source_balls_disjoint := s.source_balls_disjoint.mono
      (Metric.closedBall_subset_closedBall hle) (Metric.closedBall_subset_closedBall hle) }

/-- Continuity gives a positive smaller closed coordinate ball inside any actual
open neighborhood of the double image. -/
theorem exists_shrink_image_subset (s : DoublePointSite d y) (U : Set E4)
    (hU : IsOpen U) (hy : y.val ∈ U) :
    ∃ r : ℝ, 0 < r ∧ r ≤ s.radius ∧ s.chart '' Metric.closedBall (0 : E4) r ⊆ U := by
  have hpre : s.chart ⁻¹' U ∈ 𝓝 (0 : E4) :=
    s.smooth.continuous.continuousAt.preimage_mem_nhds (hU.mem_nhds (by rwa [s.chart_zero]))
  obtain ⟨a, ha, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hpre
  refine ⟨min a s.radius, lt_min ha s.radius_pos, min_le_right _ _, ?_⟩
  rintro z ⟨v, hv, rfl⟩
  exact hsub ((Metric.closedBall_subset_closedBall (min_le_left _ _)) hv)

end DoublePointSite
end KnotHolonomy.Dots.Development.ImmersedCobordism
