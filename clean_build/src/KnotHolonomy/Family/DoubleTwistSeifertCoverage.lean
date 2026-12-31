import KnotHolonomy.Family.DoubleTwistSeifertSeams
import Mathlib.Data.Finset.Max
import Mathlib.Topology.Order.IntermediateValue

/-!
# Actual source coverage and locality of the removed crossing cuts

The surviving literal old arcs cover every actual Circle source outside the
open removed cuts, including the fundamental-period wrap. Every closed cut
projects inside its actual crossing quarter rectangle, by an actual continuous
fixed-strand portal clock and its inverse cosine identity. No globally glued
Circle, filling disk, band surface, or genus assertion is assumed or asserted.
-/

noncomputable section
open Set Function Filter Topology
open scoped Manifold ContDiff
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

namespace KnotHolonomy.Family.DoubleTwistSeifertCoverage
open SmoothTwistBox DoubleTwistLayout DoubleTwistCurve DoubleTwistEmbedding
open DoubleTwistCrossingIndex DoubleTwistProjection DoubleTwistProjectionRegular
open DoubleTwistSeifertPermutation DoubleTwistSeifertSourcePieces DoubleTwistSeifertSeams
open KnotHolonomy.Geometry OrientedCrossingSmoothing OrientedSmoothingClockOrder
open KnotHolonomy.Unknotting.DiagramEquivalence

private theorem sourcePredecessor_exists (m : ℕ) (hm : 0 < m) (r : ℝ)
    (hne : ∀ a : CrossingDart m, r ≠ dartClock m a) :
    ∃ d : CrossingDart m, SourcePredecessor m d r := by
  classical
  let first : CrossingDart m := ((0, ⟨0, by omega⟩), 0)
  let s : Finset (CrossingDart m) := Finset.univ.filter (fun d => dartClock m d < r)
  by_cases hs : s.Nonempty
  · obtain ⟨d, hd, hmax⟩ := Finset.exists_max_image s (dartClock m) hs
    refine ⟨d, Or.inl ⟨(Finset.mem_filter.mp hd).2, ?_⟩⟩
    intro a ha
    exact hmax a (Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha⟩)
  · obtain ⟨d, _, hmax⟩ := Finset.exists_max_image Finset.univ (dartClock m)
      (show (Finset.univ : Finset (CrossingDart m)).Nonempty from ⟨first, Finset.mem_univ first⟩)
    refine ⟨d, Or.inr ⟨?_, fun a => hmax a (Finset.mem_univ a)⟩⟩
    intro a
    have hnot : ¬dartClock m a < r := by
      intro ha
      exact hs ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha⟩⟩
    exact lt_of_le_of_ne (le_of_not_gt hnot) (hne a)

private theorem cut_free_lift_mem_oldInterval (m : ℕ) (hm : 0 < m) (r : ℝ)
    (hr : r ∈ Ico 0 (period m))
    (hcut : ∀ a : CrossingDart m,
      r ∉ Ioo (beforeClock m a.1 a.2) (afterClock m a.1 a.2)) :
    ∃ d : CrossingDart m, ∃ v : ℝ,
      v ∈ Icc (oldClockStart m d) (oldClockEnd m d) ∧
      Circle.exp (2 * Real.pi / period m * r) = Circle.exp (2 * Real.pi / period m * v) := by
  have hne : ∀ a : CrossingDart m, r ≠ dartClock m a := by
    intro a heq
    apply hcut a
    rw [heq]
    exact ⟨beforeClock_lt_root m a.1 a.2, root_lt_afterClock m a.1 a.2⟩
  obtain ⟨d, hd⟩ := sourcePredecessor_exists m hm r hne
  have hafter : dartClock m d < r → afterClock m d.1 d.2 ≤ r := by
    intro hdr
    by_contra hn
    exact hcut d ⟨lt_trans (beforeClock_lt_root m d.1 d.2) hdr, lt_of_not_ge hn⟩
  have hbefore : ∀ a : CrossingDart m, r < dartClock m a → r ≤ beforeClock m a.1 a.2 := by
    intro a hra
    by_contra hn
    exact hcut a ⟨lt_of_not_ge hn, lt_trans hra (root_lt_afterClock m a.1 a.2)⟩
  rcases hd with hd | hd
  · rcases sourceSuccessor_is_actual m d with hn | hw
    · have ho : wrapOffset m d = 0 := by simp [wrapOffset, hn.1]
      have hnext : r < dartClock m (sourceSuccessor m d) := by
        by_contra hh
        have hnr : dartClock m (sourceSuccessor m d) < r :=
          lt_of_le_of_ne (le_of_not_gt hh) (Ne.symm (hne _))
        exact not_le_of_gt hn.1 (hd.2 _ hnr)
      refine ⟨d, r, ⟨hafter hd.1, ?_⟩, rfl⟩
      simpa [oldClockEnd, ho] using hbefore _ hnext
    · have ho : wrapOffset m d = period m := by simp [wrapOffset, not_lt.mpr hw.1]
      refine ⟨d, r, ⟨hafter hd.1, ?_⟩, rfl⟩
      have hb := beforeClock_mem_Ioo m (sourceSuccessor m d)
      rw [oldClockEnd, ho]
      linarith [hr.2, hb.1]
  · have hwrap : ¬dartClock m d < dartClock m (sourceSuccessor m d) := by
      exact not_lt.mpr (hd.2 _)
    have ho : wrapOffset m d = period m := by simp [wrapOffset, hwrap]
    refine ⟨d, r + period m, ⟨?_, ?_⟩, ?_⟩
    · have hs := oldClockStart_mem_Ioo m d
      linarith [hr.1, hs.2]
    · rw [oldClockEnd, ho]
      linarith [hbefore (sourceSuccessor m d) (hd.1 _)]
    · exact ((AddCircle.scaled_exp_map_periodic (T := period m)) r).symm

/-- Every actual fundamental source clock outside all open removed cuts is an
actual unit-parameter point of a surviving old source arc, including the wrap. -/
theorem fundamental_cut_free_oldArc_source (m : ℕ) (hm : 0 < m) (r : ℝ)
    (hr : r ∈ Ico 0 (period m))
    (hcut : ∀ a : CrossingDart m,
      r ∉ Ioo (beforeClock m a.1 a.2) (afterClock m a.1 a.2)) :
    ∃ d : CrossingDart m, ∃ t : ℝ, t ∈ Icc 0 1 ∧
      Circle.exp (2 * Real.pi / period m * r) =
        Circle.exp (2 * Real.pi / period m * oldClock m d t) ∧
      projectedCurve m (Circle.exp (2 * Real.pi / period m * r)) = oldArc m d t := by
  obtain ⟨d, v, hv, he⟩ := cut_free_lift_mem_oldInterval m hm r hr hcut
  let t := (v - oldClockStart m d) / (oldClockEnd m d - oldClockStart m d)
  have hL : 0 < oldClockEnd m d - oldClockStart m d := sub_pos.mpr (oldClock_start_lt_end m d)
  have ht : t ∈ Icc 0 1 := by
    constructor
    · exact div_nonneg (sub_nonneg.mpr hv.1) hL.le
    · exact (div_le_one₀ hL).mpr (by linarith [hv.2])
  have hc : oldClock m d t = v := by
    dsimp [oldClock, t]
    field_simp
    ring
  have hsource : Circle.exp (2 * Real.pi / period m * r) =
      Circle.exp (2 * Real.pi / period m * oldClock m d t) :=
    he.trans (congrArg (fun u : ℝ => Circle.exp (2 * Real.pi / period m * u)) hc.symm)
  refine ⟨d, t, ht, hsource, ?_⟩
  change projectedCurve m (Circle.exp (2 * Real.pi / period m * r)) =
    projectedCurve m (Circle.exp (2 * Real.pi / period m * oldClock m d t))
  exact congrArg (projectedCurve m) hsource

/-- Actual Circle sources outside the images of all open removed source cuts
belong to a literal surviving old arc, with their original source point kept. -/
theorem circle_cut_free_oldArc_source (m : ℕ) (hm : 0 < m) (z : Circle)
    (hcut : ∀ a : CrossingDart m, z ∉
      (fun u : ℝ => Circle.exp (2 * Real.pi / period m * u)) ''
        Ioo (beforeClock m a.1 a.2) (afterClock m a.1 a.2)) :
    ∃ d : CrossingDart m, ∃ t : ℝ, t ∈ Icc 0 1 ∧
      z = Circle.exp (2 * Real.pi / period m * oldClock m d t) ∧
      projectedCurve m z = oldArc m d t := by
  obtain ⟨r, hr, hz⟩ := scaled_exp_surjective_Ico m z
  have hc : ∀ a : CrossingDart m,
      r ∉ Ioo (beforeClock m a.1 a.2) (afterClock m a.1 a.2) := by
    intro a ha
    exact hcut a ⟨r, ha, hz⟩
  obtain ⟨d, t, ht, hs, hp⟩ := fundamental_cut_free_oldArc_source m hm r hr hc
  exact ⟨d, t, ht, hz.symm.trans hs, by simpa only [hz] using hp⟩

/-- The same fixed original branch has its positive endpoint at its own
outgoing cut, rather than at the paired branch's outgoing cut. -/
theorem strandPortalClock_positive_end_same (m : ℕ) (q : CrossingIndex m) (j : Fin 2) :
    strandPortalClock m q j (portalTime m q) = afterClock m q j := by
  simpa only [Fin.rev_rev] using strandPortalClock_positive_end m (q, Fin.rev j)

/-- Genuine IVT and actual strict source-clock order parameterize each closed
removed cut uniquely by the original fixed strand's transverse coordinate. -/
theorem closed_cut_portal_time (m : ℕ) (q : CrossingIndex m) (j : Fin 2) (u : ℝ)
    (hu : u ∈ Icc (beforeClock m q j) (afterClock m q j)) :
    ∃! t : ℝ, t ∈ Icc (-portalTime m q) (portalTime m q) ∧
      strandPortalClock m q j t = u := by
  have hT := portalTime_pos m q
  have hends : u ∈ Icc (strandPortalClock m q j (-portalTime m q))
      (strandPortalClock m q j (portalTime m q)) := by
    simpa only [strandPortalClock_negative_end m (q, j), strandPortalClock_positive_end_same] using hu
  obtain ⟨t, ht, he⟩ := intermediate_value_Icc (show -portalTime m q ≤ portalTime m q by linarith)
    (strandPortalClock_smooth m q j).continuous.continuousOn hends
  refine ⟨t, ⟨ht, he⟩, ?_⟩
  rintro s ⟨hs, hse⟩
  have hi : ∀ x : ℝ, x ∈ Icc (-portalTime m q) (portalTime m q) →
      x ∈ Ioo (-(2 * portalTime m q)) (2 * portalTime m q) := by
    intro x hx
    constructor <;> linarith [hx.1, hx.2]
  exact (strandPortalClock_strictMonoOn m q j).injOn (hi s hs) (hi t ht) (hse.trans he.symm)

/-- The whole closed portal interval has the actual transverse bound 3R/2. -/
theorem portalTime_closed_scaled_bound (m : ℕ) (q : CrossingIndex m) (t : ℝ)
    (ht : t ∈ Icc (-portalTime m q) (portalTime m q)) :
    |capSourceDirection m q * t| ≤ 3 * targetRadius m q.2 / 2 := by
  have hT : |capSourceDirection m q| * portalTime m q = 3 * targetRadius m q.2 / 2 := by
    simpa only [abs_mul, abs_of_pos (portalTime_pos m q)] using portalTime_scaled_abs m q
  calc
    |capSourceDirection m q * t| = |capSourceDirection m q| * |t| := abs_mul _ _
    _ ≤ |capSourceDirection m q| * portalTime m q :=
      mul_le_mul_of_nonneg_left (abs_le.mpr ht) (abs_nonneg _)
    _ = _ := hT

/-- Literal original projection at the actual fixed-strand portal clock. -/
theorem clockCurve_strandPortalClock (m : ℕ) (q : CrossingIndex m) (j : Fin 2) (t : ℝ) :
    clockCurve m (strandPortalClock m q j t) = PlanarLift.projection (physicalTranslation m q.1) +
      planarStrand (fullPhase m) j
        (actualInverse m q.2 (strandSign j * capSourceDirection m q * t)) := by
  let s := actualInverse m q.2 (strandSign j * capSourceDirection m q * t)
  have hb := traversalClock_mem_box m (physicalBoxTraversal q.1 j) s (actualInverse_box_bounds m q.2 _)
  change projectedCurve m (Circle.exp (2 * Real.pi / period m *
    traversalClock m (physicalBoxTraversal q.1 j) s)) = _
  rw [projectedCurve_scaled_exp m _ (box_source_mem_Ico m _ _ hb)]
  simpa only [physicalBoxTraversal_translation, physicalBoxTraversal_label, traversalClock_parameter] using
    rawProjected_box_source m (physicalBoxTraversal q.1 j) _ hb

/-- Each entire actual closed fixed-strand portal interval projects inside its
same crossing's quarter rectangle, from the actual inverse and cosine bounds. -/
theorem strandPortalClock_mem_crossingRectangle (m : ℕ) (q : CrossingIndex m) (j : Fin 2) (t : ℝ)
    (ht : t ∈ Icc (-portalTime m q) (portalTime m q)) :
    clockCurve m (strandPortalClock m q j t) ∈ crossingRectangle m q := by
  have hscaled := portalTime_closed_scaled_bound m q t ht
  have hj : |strandSign j| = 1 := by fin_cases j <;> norm_num [strandSign]
  have harg : |strandSign j * capSourceDirection m q * t| ≤ 4 * targetRadius m q.2 := by
    rw [mul_assoc, abs_mul, hj, one_mul]
    linarith [targetRadius_pos m q.2]
  have hcos := actualInverse_cosine_identity m q.2 _ harg
  have hx := cosineChart_source_range m q.2
    (actualInverse_mem_source m q.2 (strandSign j * capSourceDirection m q * t))
  rw [clockCurve_strandPortalClock]
  change |physicalTranslation m q.1 0 + actualInverse m q.2 (strandSign j * capSourceDirection m q * t) -
      (physicalTranslation m q.1 0 + rootParameter m q.2)| < 1 / 4 ∧
    |physicalTranslation m q.1 1 + strandSign j * cosineCoordinate m
        (actualInverse m q.2 (strandSign j * capSourceDirection m q * t)) - physicalTranslation m q.1 1| < 1 / 4
  constructor
  · apply abs_lt.mpr
    constructor <;> linarith [hx.1, hx.2]
  · rw [add_sub_cancel_left, hcos, abs_mul, hj, one_mul, mul_assoc, abs_mul, hj, one_mul]
    linarith [targetRadius_le m q.2]

/-- Every actual projected point in a closed removed source cut is inside its
literal crossing rectangle. Locality is a proved consequence of IVT. -/
theorem closed_cut_mem_crossingRectangle (m : ℕ) (q : CrossingIndex m) (j : Fin 2) (u : ℝ)
    (hu : u ∈ Icc (beforeClock m q j) (afterClock m q j)) :
    projectedCurve m (Circle.exp (2 * Real.pi / period m * u)) ∈ crossingRectangle m q := by
  obtain ⟨t, ⟨ht, he⟩, _⟩ := closed_cut_portal_time m q j u hu
  change clockCurve m u ∈ crossingRectangle m q
  rw [← he]
  exact strandPortalClock_mem_crossingRectangle m q j t ht

/-- Outside all literal crossing support rectangles, every actual original
Circle point is retained on a surviving old arc, with exact source equality. -/
theorem outside_crossingRectangles_oldArc_source (m : ℕ) (hm : 0 < m) (z : Circle)
    (hout : ∀ q : CrossingIndex m, projectedCurve m z ∉ crossingRectangle m q) :
    ∃ d : CrossingDart m, ∃ t : ℝ, t ∈ Icc 0 1 ∧
      z = Circle.exp (2 * Real.pi / period m * oldClock m d t) ∧
      projectedCurve m z = oldArc m d t := by
  apply circle_cut_free_oldArc_source m hm z
  intro a ha
  obtain ⟨u, hu, he⟩ := ha
  have hloc := closed_cut_mem_crossingRectangle m a.1 a.2 u ⟨hu.1.le, hu.2.le⟩
  change Circle.exp (2 * Real.pi / period m * u) = z at he
  rw [he] at hloc
  exact hout a.1 hloc

/-- The literal surviving old-piece image agrees with the actual original
diagram image outside all crossing support rectangles. No glued Circle is needed. -/
theorem outside_crossingRectangles_oldArc_image_iff (m : ℕ) (hm : 0 < m) (p : Plane)
    (hout : ∀ q : CrossingIndex m, p ∉ crossingRectangle m q) :
    (∃ d : CrossingDart m, ∃ t : ℝ, t ∈ Icc 0 1 ∧ oldArc m d t = p) ↔
      p ∈ Set.range (projectedCurve m) := by
  constructor
  · rintro ⟨d, t, _, he⟩
    refine ⟨Circle.exp (2 * Real.pi / period m * oldClock m d t), ?_⟩
    change oldArc m d t = p
    exact he
  · rintro ⟨z, hz⟩
    have houtz : ∀ q : CrossingIndex m, projectedCurve m z ∉ crossingRectangle m q := by
      simpa only [hz] using hout
    obtain ⟨d, t, ht, _, hp⟩ := outside_crossingRectangles_oldArc_source m hm z houtz
    exact ⟨d, t, ht, hp.symm.trans hz⟩
end KnotHolonomy.Family.DoubleTwistSeifertCoverage

