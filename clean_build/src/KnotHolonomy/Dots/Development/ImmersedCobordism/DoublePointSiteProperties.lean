import KnotHolonomy.Dots.Development.ImmersedCobordism.DoublePointSite

/-! # Exact topology and full-domain preimages of the constructed local sites -/
noncomputable section
open Set Function Filter Manifold
open scoped Topology ContDiff Manifold NNReal
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
namespace DoublePointSite
variable {d : ImmersedDisk K} {y : ActualDoublePoint d}

/-- The actual open coordinate-ball image. -/
def ambientOpen (s : DoublePointSite d y) : Set E4 := coordinateBall s.chart s.radius

/-- The actual compact closed coordinate-ball image. -/
def ambientClosed (s : DoublePointSite d y) : Set E4 :=
  s.chart '' Metric.closedBall (0 : E4) s.radius

/-- Both literal source closed disks over this actual image. -/
def sourceClosed (s : DoublePointSite d y) : Set E2 :=
  Metric.closedBall s.first s.radius ∪ Metric.closedBall s.second s.radius

theorem ambientOpen_subset_closed (s : DoublePointSite d y) : s.ambientOpen ⊆ s.ambientClosed :=
  image_mono Metric.ball_subset_closedBall

theorem ambientOpen_isOpen (s : DoublePointSite d y) : IsOpen s.ambientOpen :=
  coordinateBall_isOpen s.chart s.closedBall_source

theorem ambientClosed_isCompact (s : DoublePointSite d y) : IsCompact s.ambientClosed :=
  (isCompact_closedBall (0 : E4) s.radius).image s.smooth.continuous

theorem center_mem_ambientOpen (s : DoublePointSite d y) : y.val ∈ s.ambientOpen :=
  ⟨0, Metric.mem_ball_self s.radius_pos, s.chart_zero⟩

theorem ambientClosed_subset_interior (s : DoublePointSite d y) :
    s.ambientClosed ⊆ interior (PuncturedSpace d) := s.closed_image_interior

theorem sourceClosed_subset_interior (s : DoublePointSite d y) :
    s.sourceClosed ⊆ interior (PuncturedSource d) :=
  union_subset s.first_closed_interior s.second_closed_interior

theorem preimage_ambientOpen (s : DoublePointSite d y) :
    (d.map ⁻¹' s.ambientOpen) ∩ closedD2 =
      Metric.ball s.first s.radius ∪ Metric.ball s.second s.radius :=
  double_coordinateBall_preimage d s.first s.second s.chart s.closedBall_source
    s.first_plane s.second_plane s.isolation s.first_closed_interior s.second_closed_interior

/-- This concerns the source preimage of the ambient sphere, not the ambient
frontier of the immersed two-dimensional image. -/
theorem preimage_coordinateSphere (s : DoublePointSite d y) :
    (d.map ⁻¹' coordinateSphere s.chart s.radius) ∩ closedD2 =
      Metric.sphere s.first s.radius ∪ Metric.sphere s.second s.radius :=
  double_coordinateSphere_preimage d s.first s.second s.chart s.closedBall_source
    s.first_plane s.second_plane s.isolation s.first_closed_interior s.second_closed_interior

/-- The same all-sheet exclusion holds on the entire closed coordinate ball. -/
theorem preimage_ambientClosed (s : DoublePointSite d y) :
    (d.map ⁻¹' s.ambientClosed) ∩ closedD2 = s.sourceClosed := by
  have hcb : s.ambientClosed = s.ambientOpen ∪ coordinateSphere s.chart s.radius := by
    dsimp [ambientClosed, ambientOpen, coordinateBall, coordinateSphere]
    rw [← Metric.ball_union_sphere, image_union]
  rw [hcb, preimage_union, union_inter_distrib_right, s.preimage_ambientOpen,
    s.preimage_coordinateSphere]
  dsimp [sourceClosed]
  rw [← Metric.ball_union_sphere (x := s.first), ← Metric.ball_union_sphere (x := s.second)]
  ext x
  simp only [mem_union]
  tauto

theorem sourceClosed_image_subset (s : DoublePointSite d y) :
    d.map '' s.sourceClosed ⊆ s.ambientClosed := by
  rintro z ⟨x, hx, rfl⟩
  have hh : x ∈ (d.map ⁻¹' s.ambientClosed) ∩ closedD2 := by rwa [s.preimage_ambientClosed]
  exact hh.1

theorem double_images_inter_ambientOpen (s : DoublePointSite d y) :
    doubleImages d.map ∩ s.ambientOpen = {y.val} := by
  have ht : doubleImages d.map ∩ s.chart.target = {d.map s.first} := by
    simpa only [s.first_image] using s.target_double_images
  simpa only [s.first_image, ambientOpen] using! double_images_inter_coordinateBall d s.first s.chart
    s.radius_pos s.closedBall_source (by rw [s.chart_zero, s.first_image]) ht

theorem double_images_inter_ambientClosed (s : DoublePointSite d y) :
    doubleImages d.map ∩ s.ambientClosed = {y.val} := by
  apply Subset.antisymm
  · intro z hz
    have ht : z ∈ doubleImages d.map ∩ s.chart.target := by
      rcases hz.2 with ⟨v, hv, rfl⟩
      exact ⟨hz.1, s.chart.map_source (s.closedBall_source hv)⟩
    rwa [s.target_double_images] at ht
  · intro z hz
    have heq : z = y.val := hz
    subst z
    exact ⟨y.property, s.ambientOpen_subset_closed s.center_mem_ambientOpen⟩

end DoublePointSite
end KnotHolonomy.Dots.Development.ImmersedCobordism
