import KnotHolonomy.Dots.Development.ImmersedCobordism.DoublePointInterior

/-! # Exact source preimages of an actual ambient double-point coordinate ball and sphere -/
noncomputable section
open Set Function Filter Manifold
open scoped Topology ContDiff Manifold NNReal
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType

/-- Every actual closed-disk preimage of the coordinate ball belongs to the union
of the two literal source balls. The constructed radius separately proves these
balls disjoint. The converse here is the actual plane identity. -/
theorem double_coordinateBall_preimage_iff (d : ImmersedDisk K) (p q : E2)
    (e : OpenPartialHomeomorph E4 E4) {r : ℝ}
    (hball : Metric.closedBall (0 : E4) r ⊆ e.source)
    (hfirst : ∀ u, e (sourcePlane u) = d.map (p + u))
    (hsecond : ∀ u, e (secondPlane u) = d.map (q + u))
    (hiso : ∀ x ∈ closedD2, d.map x ∈ e.target →
      (sourcePlane (x - p) ∈ e.source ∧ e.symm (d.map x) = sourcePlane (x - p)) ∨
      (secondPlane (x - q) ∈ e.source ∧ e.symm (d.map x) = secondPlane (x - q)))
    {x : E2} (hx : x ∈ closedD2) :
    d.map x ∈ coordinateBall e r ↔ x ∈ Metric.ball p r ∪ Metric.ball q r := by
  constructor
  · intro hy
    obtain ⟨v, hv, heq⟩ := hy
    have hs := hball (Metric.ball_subset_closedBall hv)
    have hyt : d.map x ∈ e.target := heq ▸ e.map_source hs
    have hi : e.symm (d.map x) ∈ Metric.ball (0 : E4) r := by
      rw [← heq, e.left_inv hs]
      exact hv
    rcases hiso x hx hyt with ⟨_, hleft⟩ | ⟨_, hright⟩
    · left
      rw [hleft] at hi
      simpa only [Metric.mem_ball, dist_zero_right, sourcePlane_norm, dist_eq_norm, sub_zero] using hi
    · right
      rw [hright] at hi
      simpa only [Metric.mem_ball, dist_zero_right, secondPlane_norm, dist_eq_norm, sub_zero] using hi
  · rintro (hleft | hright)
    · refine ⟨sourcePlane (x - p), ?_, ?_⟩
      · simpa only [Metric.mem_ball, dist_zero_right, sourcePlane_norm, dist_eq_norm, sub_zero] using hleft
      · rw [hfirst]
        congr 1
        abel
    · refine ⟨secondPlane (x - q), ?_, ?_⟩
      · simpa only [Metric.mem_ball, dist_zero_right, secondPlane_norm, dist_eq_norm, sub_zero] using hright
      · rw [hsecond]
        congr 1
        abel

/-- The actual ambient coordinate sphere cuts out exactly the two source circles;
this is an inverse-image statement, not an ambient frontier of the immersed image. -/
theorem double_coordinateSphere_preimage_iff (d : ImmersedDisk K) (p q : E2)
    (e : OpenPartialHomeomorph E4 E4) {r : ℝ}
    (hball : Metric.closedBall (0 : E4) r ⊆ e.source)
    (hfirst : ∀ u, e (sourcePlane u) = d.map (p + u))
    (hsecond : ∀ u, e (secondPlane u) = d.map (q + u))
    (hiso : ∀ x ∈ closedD2, d.map x ∈ e.target →
      (sourcePlane (x - p) ∈ e.source ∧ e.symm (d.map x) = sourcePlane (x - p)) ∨
      (secondPlane (x - q) ∈ e.source ∧ e.symm (d.map x) = secondPlane (x - q)))
    {x : E2} (hx : x ∈ closedD2) :
    d.map x ∈ coordinateSphere e r ↔ x ∈ Metric.sphere p r ∪ Metric.sphere q r := by
  constructor
  · rintro ⟨v, hv, heq⟩
    have hs := hball (Metric.sphere_subset_closedBall hv)
    have hyt : d.map x ∈ e.target := heq ▸ e.map_source hs
    have hi : e.symm (d.map x) ∈ Metric.sphere (0 : E4) r := by
      rw [← heq, e.left_inv hs]
      exact hv
    rcases hiso x hx hyt with ⟨_, hleft⟩ | ⟨_, hright⟩
    · left
      rw [hleft] at hi
      simpa only [Metric.mem_sphere, dist_zero_right, sourcePlane_norm, dist_eq_norm, sub_zero] using hi
    · right
      rw [hright] at hi
      simpa only [Metric.mem_sphere, dist_zero_right, secondPlane_norm, dist_eq_norm, sub_zero] using hi
  · rintro (hleft | hright)
    · refine ⟨sourcePlane (x - p), ?_, ?_⟩
      · simpa only [Metric.mem_sphere, dist_zero_right, sourcePlane_norm, dist_eq_norm, sub_zero] using hleft
      · rw [hfirst]
        congr 1
        abel
    · refine ⟨secondPlane (x - q), ?_, ?_⟩
      · simpa only [Metric.mem_sphere, dist_zero_right, secondPlane_norm, dist_eq_norm, sub_zero] using hright
      · rw [hsecond]
        congr 1
        abel

/-- Exact equality for the full original closed-disk domain, once both actual
source balls have the proved interior containment. -/
theorem double_coordinateBall_preimage (d : ImmersedDisk K) (p q : E2)
    (e : OpenPartialHomeomorph E4 E4) {r : ℝ}
    (hball : Metric.closedBall (0 : E4) r ⊆ e.source)
    (hfirst : ∀ u, e (sourcePlane u) = d.map (p + u))
    (hsecond : ∀ u, e (secondPlane u) = d.map (q + u))
    (hiso : ∀ x ∈ closedD2, d.map x ∈ e.target →
      (sourcePlane (x - p) ∈ e.source ∧ e.symm (d.map x) = sourcePlane (x - p)) ∨
      (secondPlane (x - q) ∈ e.source ∧ e.symm (d.map x) = secondPlane (x - q)))
    (hp : Metric.closedBall p r ⊆ interior (PuncturedSource d))
    (hq : Metric.closedBall q r ⊆ interior (PuncturedSource d)) :
    (d.map ⁻¹' coordinateBall e r) ∩ closedD2 = Metric.ball p r ∪ Metric.ball q r := by
  ext x
  constructor
  · intro hx
    exact (double_coordinateBall_preimage_iff d p q e hball hfirst hsecond hiso hx.2).mp hx.1
  · intro hx
    have hclosed : x ∈ closedD2 := by
      rcases hx with hx | hx
      · exact (interior_subset (hp (Metric.ball_subset_closedBall hx))).1
      · exact (interior_subset (hq (Metric.ball_subset_closedBall hx))).1
    exact ⟨(double_coordinateBall_preimage_iff d p q e hball hfirst hsecond hiso hclosed).mpr hx, hclosed⟩

theorem double_coordinateSphere_preimage (d : ImmersedDisk K) (p q : E2)
    (e : OpenPartialHomeomorph E4 E4) {r : ℝ}
    (hball : Metric.closedBall (0 : E4) r ⊆ e.source)
    (hfirst : ∀ u, e (sourcePlane u) = d.map (p + u))
    (hsecond : ∀ u, e (secondPlane u) = d.map (q + u))
    (hiso : ∀ x ∈ closedD2, d.map x ∈ e.target →
      (sourcePlane (x - p) ∈ e.source ∧ e.symm (d.map x) = sourcePlane (x - p)) ∨
      (secondPlane (x - q) ∈ e.source ∧ e.symm (d.map x) = secondPlane (x - q)))
    (hp : Metric.closedBall p r ⊆ interior (PuncturedSource d))
    (hq : Metric.closedBall q r ⊆ interior (PuncturedSource d)) :
    (d.map ⁻¹' coordinateSphere e r) ∩ closedD2 = Metric.sphere p r ∪ Metric.sphere q r := by
  ext x
  constructor
  · intro hx
    exact (double_coordinateSphere_preimage_iff d p q e hball hfirst hsecond hiso hx.2).mp hx.1
  · intro hx
    have hclosed : x ∈ closedD2 := by
      rcases hx with hx | hx
      · exact (interior_subset (hp (Metric.sphere_subset_closedBall hx))).1
      · exact (interior_subset (hq (Metric.sphere_subset_closedBall hx))).1
    exact ⟨(double_coordinateSphere_preimage_iff d p q e hball hfirst hsecond hiso hclosed).mpr hx, hclosed⟩

end KnotHolonomy.Dots.Development.ImmersedCobordism
