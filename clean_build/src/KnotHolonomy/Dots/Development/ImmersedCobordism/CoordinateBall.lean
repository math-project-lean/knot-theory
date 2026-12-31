import KnotHolonomy.Dots.Development.ImmersedCobordism.IsolatedChart

/-!
# Actual coordinate-ball puncture and its ambient frontier

Here, unlike `source_boundary_image`, the frontier is legitimately an ambient
E4 frontier: the image of a full-dimensional Euclidean ball under a local
ambient diffeomorphism. The boundary is exactly the image of its round sphere.
-/
noncomputable section
open Set Function Filter Manifold
open scoped Topology ContDiff Manifold NNReal
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType

/-- The actual open ambient ball in the constructed coordinates. -/
def coordinateBall (e : OpenPartialHomeomorph E4 E4) (r : ℝ) : Set E4 :=
  e '' Metric.ball (0 : E4) r

/-- Its actual parametrized spherical boundary, before equipping the image with any atlas. -/
def coordinateSphere (e : OpenPartialHomeomorph E4 E4) (r : ℝ) : Set E4 :=
  e '' Metric.sphere (0 : E4) r

theorem coordinateBall_isOpen (e : OpenPartialHomeomorph E4 E4) {r : ℝ}
    (hsub : Metric.closedBall (0 : E4) r ⊆ e.source) : IsOpen (coordinateBall e r) :=
  e.isOpen_image_of_subset_source Metric.isOpen_ball (Metric.ball_subset_closedBall.trans hsub)

theorem closure_coordinateBall (e : OpenPartialHomeomorph E4 E4) (hc : Continuous e)
    {r : ℝ} (hr : 0 < r) :
    closure (coordinateBall e r) = e '' Metric.closedBall (0 : E4) r := by
  apply Subset.antisymm
  · apply closure_minimal (image_mono Metric.ball_subset_closedBall)
    exact ((isCompact_closedBall (0 : E4) r).image hc).isClosed
  · rw [← closure_ball (0 : E4) hr.ne']
    exact image_closure_subset_closure_image hc

theorem frontier_coordinateBall (e : OpenPartialHomeomorph E4 E4) (hc : Continuous e)
    {r : ℝ} (hr : 0 < r) (hsub : Metric.closedBall (0 : E4) r ⊆ e.source) :
    frontier (coordinateBall e r) = coordinateSphere e r := by
  rw [frontier, closure_coordinateBall e hc hr, (coordinateBall_isOpen e hsub).interior_eq]
  change e '' Metric.closedBall (0 : E4) r \ e '' Metric.ball (0 : E4) r = _
  rw [← (e.injOn.mono hsub).image_sdiff_subset Metric.ball_subset_closedBall,
    Metric.closedBall_sdiff_ball]
  rfl

/-- On the actual inner end, inverse ambient coordinates are exactly the scaled
frozen standard unknot. This is the literal normalization identity. -/
theorem innerEnd_inverse_coordinates (d : ImmersedDisk K) {p : E2}
    (e : OpenPartialHomeomorph E4 E4)
    (hplane : ∀ u, e (sourcePlane u) = d.map (p + u))
    {r : ℝ} (hr : 0 < r) (hsub : Metric.closedBall (0 : E4) r ⊆ e.source) (z : Circle) :
    e.symm (innerEnd d p r z) = r • ambientKnot unknotRepresentative z := by
  have hmem : r • ambientKnot unknotRepresentative z ∈ e.source := by
    apply hsub
    simp [Metric.mem_closedBall, dist_zero_right, norm_smul, abs_of_pos hr]
  have heq : e (r • ambientKnot unknotRepresentative z) = innerEnd d p r z := by
    rw [← sourcePlane_circlePoint, ← map_smul, hplane]
    rfl
  rw [← heq, e.left_inv hmem]

/-- Every point of the parametrized new end lies on the actual ambient coordinate sphere. -/
theorem innerEnd_mem_coordinateSphere (d : ImmersedDisk K) {p : E2}
    (e : OpenPartialHomeomorph E4 E4)
    (hplane : ∀ u, e (sourcePlane u) = d.map (p + u))
    {r : ℝ} (hr : 0 < r) (z : Circle) : innerEnd d p r z ∈ coordinateSphere e r := by
  refine ⟨r • ambientKnot unknotRepresentative z, ?_, ?_⟩
  · simp [norm_smul, abs_of_pos hr]
  · rw [← sourcePlane_circlePoint, ← map_smul, hplane]
    rfl

/-- The ambient coordinate sphere meets the entire actual disk in exactly the
parametrized inner end, using the compactness-derived exclusion of other sheets. -/
theorem disk_inter_coordinateSphere (d : ImmersedDisk K) {p : E2}
    (e : OpenPartialHomeomorph E4 E4)
    (hplane : ∀ u, e (sourcePlane u) = d.map (p + u))
    (hisolate : ∀ q ∈ closedD2, d.map q ∈ e.target →
      sourcePlane (q - p) ∈ e.source ∧ e.symm (d.map q) = sourcePlane (q - p))
    {r : ℝ} (hr : 0 < r) (hsub : Metric.closedBall (0 : E4) r ⊆ e.source)
    (hsource : Metric.closedBall p r ⊆ interiorD2) :
    (d.map '' closedD2) ∩ coordinateSphere e r = range (innerEnd d p r) := by
  ext x
  constructor
  · rintro ⟨⟨q, hq, rfl⟩, v, hv, heq⟩
    have hvs : v ∈ e.source := hsub (Metric.sphere_subset_closedBall hv)
    have htarget : d.map q ∈ e.target := heq ▸ e.map_source hvs
    have hinv := (hisolate q hq htarget).2
    have hvcoord : v = sourcePlane (q - p) := by
      rw [← hinv, ← heq, e.left_inv hvs]
    have hqdist : dist q p = r := by
      have hnorm : ‖v‖ = r := by simpa [Metric.mem_sphere, dist_zero_right] using hv
      rw [hvcoord, sourcePlane_norm] at hnorm
      simpa only [dist_eq_norm] using hnorm
    have hqsphere : q ∈ Metric.sphere p r := hqdist
    rw [← range_innerSource p hr] at hqsphere
    obtain ⟨z, hz⟩ := hqsphere
    exact ⟨z, by rw [innerEnd, hz]⟩
  · rintro ⟨z, rfl⟩
    exact ⟨⟨innerSource p r z, interiorD2_subset_closedD2
      (hsource (innerSource_dist p hr z).le), rfl⟩,
      innerEnd_mem_coordinateSphere d e hplane hr z⟩

/-- In normalized inverse coordinates, the new end is the supplied actual standard
unknot representative, pointwise with its original Circle parametrization. -/
theorem innerEnd_normalizes_to_standard_unknot (d : ImmersedDisk K) {p : E2}
    (e : OpenPartialHomeomorph E4 E4)
    (hplane : ∀ u, e (sourcePlane u) = d.map (p + u))
    {r : ℝ} (hr : 0 < r) (hsub : Metric.closedBall (0 : E4) r ⊆ e.source) (z : Circle) :
    r⁻¹ • e.symm (innerEnd d p r z) = ambientKnot unknotRepresentative z := by
  rw [innerEnd_inverse_coordinates d e hplane hr hsub, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]


/-- Source-radius deletion agrees exactly with deletion of the constructed ambient
coordinate ball, on the entire supplied disk image. This is the normalization bridge. -/
theorem puncturedImage_eq_ambient_deletion (d : ImmersedDisk K) {p : E2}
    (e : OpenPartialHomeomorph E4 E4)
    (hplane : ∀ u, e (sourcePlane u) = d.map (p + u))
    (hisolate : ∀ q ∈ closedD2, d.map q ∈ e.target →
      sourcePlane (q - p) ∈ e.source ∧ e.symm (d.map q) = sourcePlane (q - p))
    {r : ℝ} (hsub : Metric.closedBall (0 : E4) r ⊆ e.source) :
    puncturedImage d p r = (d.map '' closedD2) \ coordinateBall e r := by
  ext x
  constructor
  · rintro ⟨q, hq, rfl⟩
    refine ⟨⟨q, hq.1, rfl⟩, ?_⟩
    rintro ⟨v, hv, heq⟩
    have hvs : v ∈ e.source := hsub (Metric.ball_subset_closedBall hv)
    have hinv := (hisolate q hq.1 (heq ▸ e.map_source hvs)).2
    have hvcoord : v = sourcePlane (q - p) := by rw [← hinv, ← heq, e.left_inv hvs]
    have hvnorm : ‖v‖ < r := by simpa [Metric.mem_ball, dist_zero_right] using hv
    rw [hvcoord, sourcePlane_norm] at hvnorm
    exact hq.2 (by simpa only [Metric.mem_ball, dist_eq_norm] using hvnorm)
  · rintro ⟨⟨q, hq, rfl⟩, hnot⟩
    refine ⟨q, ⟨hq, ?_⟩, rfl⟩
    intro hball
    apply hnot
    refine ⟨sourcePlane (q - p), ?_, ?_⟩
    · have hnorm : ‖q - p‖ < r := by simpa only [Metric.mem_ball, dist_eq_norm] using hball
      simpa only [Metric.mem_ball, dist_zero_right, sourcePlane_norm] using hnorm
    · rw [hplane]
      congr 1
      abel

end KnotHolonomy.Dots.Development.ImmersedCobordism
