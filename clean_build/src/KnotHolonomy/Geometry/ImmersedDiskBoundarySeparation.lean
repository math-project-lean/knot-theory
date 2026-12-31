import KnotHolonomy.Geometry.ImmersedDiskFiniteness
import Mathlib.Topology.Order.Compact

/-!
# Actual separation of an immersed disk near its embedded boundary

The finite actual ordered coincidence pairs all have interior sources. A single
radius below one therefore contains every source in such a pair. On the closed
outer annulus, the actual map has no coincidence with any different closed-disk
source. Its compact restriction is an actual closed embedding. Separately, every
closed source core of radius below one has an actual image norm bound below one.
No map is changed, and no radial collar or straightening is assumed.
-/

noncomputable section
open Set Function
open scoped Topology ContDiff EuclideanSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

namespace KnotHolonomy.Geometry.ImmersedDiskBoundarySeparation
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Topology.CompactDoublePoints
open KnotHolonomy.Geometry.ImmersedDiskFiniteness

/-- A finite actual set of interior source pairs lies inside a common radius
strictly between zero and one, including when the pair set is empty. -/
theorem finite_pairs_uniform_radius (s : Set (ClosedDisk × ClosedDisk)) (hs : s.Finite)
    (hinterior : ∀ p ∈ s, ‖(p.1 : E2)‖ < 1 ∧ ‖(p.2 : E2)‖ < 1) :
    ∃ r ∈ Ioo (0 : ℝ) 1, ∀ p ∈ s, ‖(p.1 : E2)‖ < r ∧ ‖(p.2 : E2)‖ < r := by
  let g : ClosedDisk × ClosedDisk → ℝ := fun p => max ‖(p.1 : E2)‖ ‖(p.2 : E2)‖
  let values : Set ℝ := insert 0 (g '' s)
  have hfinite : values.Finite := (hs.image g).insert 0
  have hzero : (0 : ℝ) ∈ values := by simp only [values, mem_insert_iff, true_or]
  obtain ⟨M, hM⟩ := hfinite.isCompact.exists_isGreatest ⟨0, hzero⟩
  have hvalues : ∀ x ∈ values, x < 1 := by
    intro x hx
    rcases mem_insert_iff.mp hx with rfl | hx
    · norm_num
    · obtain ⟨p, hp, rfl⟩ := hx
      exact max_lt (hinterior p hp).1 (hinterior p hp).2
  have hMlt : M < 1 := hvalues M hM.1
  have hMnonneg : 0 ≤ M := hM.2 hzero
  have hMr : M < (M + 1) / 2 := by linarith
  refine ⟨(M + 1) / 2, ⟨by linarith, by linarith⟩, ?_⟩
  intro p hp
  have hgM : g p ≤ M := hM.2 (mem_insert_of_mem 0 (mem_image_of_mem g hp))
  exact ⟨lt_of_le_of_lt ((le_max_left _ _).trans hgM) hMr,
    lt_of_le_of_lt ((le_max_right _ _).trans hgM) hMr⟩

/-- Every actual closed-disk distinct coincidence source lies inside a common
radius below one; this uses actual pair finiteness, not just image finiteness. -/
theorem exists_coincidence_core_radius (K : Representative) (f : E2 → E4)
    (hf : ContDiff ℝ ∞ f)
    (hregular : ∀ p ∈ closedD2, Injective (fderiv ℝ f p))
    (hboundary : ∀ z : Circle, f (circlePoint z) = ambientKnot K z)
    (hinterior : ∀ p ∈ interiorD2, ‖f p‖ < 1)
    (htransverse : ∀ p ∈ interiorD2, ∀ q ∈ interiorD2,
      p ≠ q → f p = f q → doublePointDeterminant f p q ≠ 0) :
    ∃ r ∈ Ioo (0 : ℝ) 1, ∀ p ∈ closedD2, ∀ q ∈ closedD2,
      p ≠ q → f p = f q → ‖p‖ < r ∧ ‖q‖ < r := by
  have hpairs := orderedDoublePairs_closedDiskMap_finite K f hf hregular hboundary
    hinterior htransverse
  have hInteriorPairs : ∀ p ∈ orderedDoublePairs (closedDiskMap f),
      ‖(p.1 : E2)‖ < 1 ∧ ‖(p.2 : E2)‖ < 1 := by
    intro p hp
    have hne : (p.1 : E2) ≠ (p.2 : E2) := fun he => hp.1 (Subtype.ext he)
    obtain ⟨hpI, hqI⟩ := distinct_coincident_closed_points_interior K f hboundary
      hinterior p.1 p.2 p.1.property p.2.property hne hp.2
    exact ⟨by simpa only [interiorD2, Metric.mem_ball, dist_zero_right] using hpI,
      by simpa only [interiorD2, Metric.mem_ball, dist_zero_right] using hqI⟩
  obtain ⟨r, hr, hPairsRadius⟩ := finite_pairs_uniform_radius _ hpairs hInteriorPairs
  refine ⟨r, hr, ?_⟩
  intro p hp q hq hpq heq
  exact hPairsRadius (⟨p, hp⟩, ⟨q, hq⟩)
    ⟨fun he => hpq (congrArg Subtype.val he), heq⟩

/-- The literal closed outer source annulus inside the closed unit disk. -/
def closedOuterAnnulus (r : ℝ) : Set E2 := closedD2 ∩ {p | r ≤ ‖p‖}

@[simp] theorem mem_closedOuterAnnulus (r : ℝ) (p : E2) :
    p ∈ closedOuterAnnulus r ↔ r ≤ ‖p‖ ∧ ‖p‖ ≤ 1 := by
  simp only [closedOuterAnnulus, mem_inter_iff, mem_ofPred_eq, closedD2,
    Metric.mem_closedBall, dist_zero_right]
  exact and_comm

theorem closedOuterAnnulus_subset_closedD2 (r : ℝ) : closedOuterAnnulus r ⊆ closedD2 :=
  inter_subset_left

theorem closedOuterAnnulus_isCompact (r : ℝ) : IsCompact (closedOuterAnnulus r) :=
  closedD2_isCompact.inter_right (isClosed_le continuous_const continuous_norm)

/-- An outer source point cannot coincide with any different closed-disk source
once all actual distinct coincidence sources lie below the radius. -/
theorem outer_annulus_separated_of_pair_bound (f : E2 → E4) (r : ℝ)
    (hbound : ∀ p ∈ closedD2, ∀ q ∈ closedD2,
      p ≠ q → f p = f q → ‖p‖ < r ∧ ‖q‖ < r) :
    ∀ p ∈ closedOuterAnnulus r, ∀ q ∈ closedD2, f p = f q → p = q := by
  intro p hp q hq heq
  by_contra hne
  exact (not_lt_of_ge hp.2) (hbound p hp.1 q hq hne heq).1

/-- The actual source-annulus subtype, with its inherited topology. -/
abbrev ClosedOuterAnnulus (r : ℝ) := {p : E2 // p ∈ closedOuterAnnulus r}

/-- The actual original map restricted to the actual closed source annulus. -/
def outerAnnulusMap (f : E2 → E4) (r : ℝ) : ClosedOuterAnnulus r → E4 := fun p => f p

/-- A continuous separated closed annulus is an actual closed embedding, by
compactness of its actual source and Hausdorffness of the actual target. -/
theorem outerAnnulusMap_isClosedEmbedding (f : E2 → E4) (hf : Continuous f) (r : ℝ)
    (hseparated : ∀ p ∈ closedOuterAnnulus r, ∀ q ∈ closedD2, f p = f q → p = q) :
    _root_.Topology.IsClosedEmbedding (outerAnnulusMap f r) := by
  let : CompactSpace (ClosedOuterAnnulus r) :=
    isCompact_iff_compactSpace.mp (closedOuterAnnulus_isCompact r)
  apply (hf.comp continuous_subtype_val).isClosedEmbedding
  intro p q heq
  exact Subtype.ext (hseparated p p.property q q.property.1 heq)

/-- Every actual compact source core with radius below one has an actual uniform
image norm bound below one. The strict radius condition includes its closed boundary. -/
theorem source_core_image_norm_bound (f : E2 → E4) (hf : Continuous f)
    (hinterior : ∀ p ∈ interiorD2, ‖f p‖ < 1)
    (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) 1) :
    ∃ c ∈ Ico (0 : ℝ) 1, ∀ p : E2, ‖p‖ ≤ r → ‖f p‖ ≤ c := by
  have hcore : IsCompact (Metric.closedBall (0 : E2) r) := isCompact_closedBall _ _
  have hzero : (0 : E2) ∈ Metric.closedBall (0 : E2) r := by
    simpa only [Metric.mem_closedBall, dist_self] using hr.1.le
  obtain ⟨p, hp, hmax⟩ := hcore.exists_isMaxOn ⟨0, hzero⟩ hf.norm.continuousOn
  have hpNorm : ‖p‖ ≤ r := by
    simpa only [Metric.mem_closedBall, dist_zero_right] using hp
  have hpInterior : p ∈ interiorD2 := by
    simpa only [interiorD2, Metric.mem_ball, dist_zero_right] using hpNorm.trans_lt hr.2
  refine ⟨‖f p‖, ⟨norm_nonneg _, hinterior p hpInterior⟩, ?_⟩
  intro q hq
  exact (isMaxOn_iff.mp hmax) q (by simpa only [Metric.mem_closedBall, dist_zero_right] using hq)

/-- The actual unchanged map has a separated embedded outer annulus and a
compact source core whose entire actual image stays uniformly inside the ball.
All bounds follow from geometric hypotheses; no collar straightening is assumed. -/
theorem exists_boundary_separation (K : Representative) (f : E2 → E4)
    (hf : ContDiff ℝ ∞ f)
    (hregular : ∀ p ∈ closedD2, Injective (fderiv ℝ f p))
    (hboundary : ∀ z : Circle, f (circlePoint z) = ambientKnot K z)
    (hinterior : ∀ p ∈ interiorD2, ‖f p‖ < 1)
    (htransverse : ∀ p ∈ interiorD2, ∀ q ∈ interiorD2,
      p ≠ q → f p = f q → doublePointDeterminant f p q ≠ 0) :
    ∃ r ∈ Ioo (0 : ℝ) 1,
      (∀ p ∈ closedD2, ∀ q ∈ closedD2,
        p ≠ q → f p = f q → ‖p‖ < r ∧ ‖q‖ < r) ∧
      (∀ p ∈ closedOuterAnnulus r, ∀ q ∈ closedD2, f p = f q → p = q) ∧
      _root_.Topology.IsClosedEmbedding (outerAnnulusMap f r) ∧
      ∃ c ∈ Ico (0 : ℝ) 1, ∀ p : E2, ‖p‖ ≤ r → ‖f p‖ ≤ c := by
  obtain ⟨r, hr, hbound⟩ := exists_coincidence_core_radius K f hf hregular hboundary
    hinterior htransverse
  have hseparated := outer_annulus_separated_of_pair_bound f r hbound
  exact ⟨r, hr, hbound, hseparated,
    outerAnnulusMap_isClosedEmbedding f hf.continuous r hseparated,
    source_core_image_norm_bound f hf.continuous hinterior r hr⟩

end KnotHolonomy.Geometry.ImmersedDiskBoundarySeparation