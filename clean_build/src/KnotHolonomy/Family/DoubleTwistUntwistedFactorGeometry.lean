import KnotHolonomy.Family.DoubleTwistOriginalUntwist

/-! Whole-factor geometry for the original spatial open cover. The target is
the literal compact image of the original-width planar baseline, not an assumed
handlebody or a desired free-group factor. No factor group or boundary word
classification is an input. -/

noncomputable section
open Set Function
open scoped BigOperators unitInterval
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

namespace KnotHolonomy.Family.DoubleTwistUntwistedFactorGeometry

open SmoothTwistBox DoubleTwistLayout DoubleTwistCurve DoubleTwistIntervals
open DoubleTwistPieceData DoubleTwistPieceEvaluations DoubleTwistPieceSeparation
open DoubleTwistComplementCover DoubleTwistOriginalUntwist
open TwistCancellationMotion (radiusSquared)

/-- The same actual-width rounded planar image on the full closed source clock. -/
def baselineImage (m : ℕ) : Set Space := baseline m '' Icc 0 (period m)

theorem baselineImage_isCompact (m : ℕ) : IsCompact (baselineImage m) :=
  isCompact_Icc.image (baseline_smooth m).continuous

theorem baselineImage_isClosed (m : ℕ) : IsClosed (baselineImage m) :=
  (baselineImage_isCompact m).isClosed

theorem baseline_planar (m : ℕ) (t : ℝ) : baseline m t 2 = 0 := by
  simp [baseline, startPoint, runVelocity, velocityJump, Fin.sum_univ_succ]

theorem baselineImage_planar (m : ℕ) (p : Space) (hp : p ∈ baselineImage m) : p 2 = 0 := by
  obtain ⟨t, ht, rfl⟩ := hp
  exact baseline_planar m t

theorem runPoint_zero_kStrand (m : ℕ) (t : ℝ) :
    runPoint m 0 t = kCenter + strand (fullPhase m) 0 (t - 1) := by
  ext j
  fin_cases j <;> simp [runPoint, runAffine, runCorrection, correction, straight, kCenter, strand]

theorem runPoint_four_lStrand (m : ℕ) (t : ℝ) :
    runPoint m 4 t = lCenter m + strand (fullPhase m) 1 (t - 5 * width m - 25) := by
  ext j
  fin_cases j <;> simp [runPoint, runAffine, runCorrection, correction, straight, lCenter, strand]
  all_goals ring

/-- Each of the nine actual closed run intervals is straightened on the left
halfspace; the opposite L correction is genuinely in its initial collar. -/
theorem kForward_runPoint_left (m : ℕ) (r : Fin 9) (t : ℝ) (ht : t ∈ runInterval m r)
    (hx : runPoint m r t 0 < cutAxis m + 1) : kForward m (runPoint m r t) = runAffine m r t := by
  have hw := width_ge_two m
  rw [runPoint_axial] at hx
  fin_cases r
  · change kForward m (runPoint m 0 t) = runAffine m 0 t
    rw [runPoint_zero_kStrand, kForward_original_strand]
    ext j
    fin_cases j <;> simp [kCenter, straight, runAffine]
  · change kForward m (runPoint m 1 t) = runAffine m 1 t
    norm_num [runAffine, cutAxis] at hx
    linarith
  · change kForward m (runPoint m 2 t) = runAffine m 2 t
    have hz : correction m 0 (3 * width m + 9 - t) = 0 := by
      apply correction_zero_collar
      left
      norm_num [runAffine, cutAxis] at hx
      linarith
    have he : runPoint m 2 t = kCenter + strand (fullPhase m) 1 (4 * width m + 13 - t) := by
      change runAffine m 2 t + (correction m 0 (3 * width m + 9 - t) +
        correction m 1 (4 * width m + 13 - t)) = _
      rw [hz, zero_add]
      ext j
      fin_cases j <;> simp [runAffine, correction, straight, kCenter, strand]
      all_goals ring
    rw [he, kForward_original_strand]
    ext j
    fin_cases j <;> simp [kCenter, straight, runAffine]
    all_goals ring
  · change kForward m (runPoint m 3 t) = runAffine m 3 t
    have he : runPoint m 3 t = runAffine m 3 t := by simp [runPoint, runCorrection]
    rw [he]
    apply kForward_initial_fixed
    norm_num [runAffine]
  · change kForward m (runPoint m 4 t) = runAffine m 4 t
    have hz : correction m 1 (t - 5 * width m - 25) = 0 := by
      apply correction_zero_collar
      left
      norm_num [runAffine, cutAxis] at hx
      linarith
    have he : runPoint m 4 t = runAffine m 4 t := by simp [runPoint, runCorrection, hz]
    rw [he]
    apply kForward_outer_fixed
    norm_num [radiusSquared, runAffine]
  · change kForward m (runPoint m 5 t) = runAffine m 5 t
    norm_num [runAffine, cutAxis] at hx
    linarith
  · change kForward m (runPoint m 6 t) = runAffine m 6 t
    have he : runPoint m 6 t = runAffine m 6 t := by simp [runPoint, runCorrection]
    rw [he]
    apply kForward_outer_fixed
    norm_num [radiusSquared, runAffine]
  · change kForward m (runPoint m 7 t) = runAffine m 7 t
    have he : runPoint m 7 t = runAffine m 7 t := by simp [runPoint, runCorrection]
    rw [he]
    apply kForward_initial_fixed
    norm_num [runAffine]
  · change kForward m (runPoint m 8 t) = runAffine m 8 t
    have he : runPoint m 8 t = runAffine m 8 t := by simp [runPoint, runCorrection]
    rw [he]
    apply kForward_initial_fixed
    have hhi := ht.2
    norm_num [runInterval, runEnd] at hhi
    change t - period m - 1 ≤ 0
    linarith

/-- Each actual run on the right is straightened with the completed-end L
normalization; the opposite K correction is genuinely in its completed collar. -/
theorem lForward_runPoint_right (m : ℕ) (r : Fin 9) (t : ℝ) (ht : t ∈ runInterval m r)
    (hx : cutAxis m - 1 < runPoint m r t 0) : lForward m (runPoint m r t) = runAffine m r t := by
  have hw := width_ge_two m
  rw [runPoint_axial] at hx
  fin_cases r
  · change lForward m (runPoint m 0 t) = runAffine m 0 t
    have hz : correction m 0 (t - 1) = 0 := by
      apply correction_zero_collar
      right
      norm_num [runAffine, cutAxis, width] at hx ⊢
      linarith
    have he : runPoint m 0 t = runAffine m 0 t := by simp [runPoint, runCorrection, hz]
    rw [he]
    apply lForward_outer_fixed
    norm_num [radiusSquared, lAxisShift, runAffine]
  · change lForward m (runPoint m 1 t) = runAffine m 1 t
    have he : runPoint m 1 t = runAffine m 1 t := by simp [runPoint, runCorrection]
    rw [he]
    apply lForward_completed_fixed
    norm_num [runAffine, width]
    linarith
  · change lForward m (runPoint m 2 t) = runAffine m 2 t
    have hz : correction m 1 (4 * width m + 13 - t) = 0 := by
      apply correction_zero_collar
      right
      norm_num [runAffine, cutAxis, width] at hx ⊢
      linarith
    have he : runPoint m 2 t = lCenter m + strand (fullPhase m) 0 (3 * width m + 9 - t) := by
      change runAffine m 2 t + (correction m 0 (3 * width m + 9 - t) +
        correction m 1 (4 * width m + 13 - t)) = _
      rw [hz, add_zero]
      ext j
      fin_cases j <;> simp [runAffine, correction, straight, lCenter, strand]
      all_goals ring
    rw [he, lForward_original_strand]
    ext j
    fin_cases j <;> simp [lCenter, straight, runAffine]
    all_goals ring
  · change lForward m (runPoint m 3 t) = runAffine m 3 t
    norm_num [runAffine, cutAxis] at hx
    linarith
  · change lForward m (runPoint m 4 t) = runAffine m 4 t
    rw [runPoint_four_lStrand, lForward_original_strand]
    ext j
    fin_cases j <;> simp [lCenter, straight, runAffine]
    all_goals ring
  · change lForward m (runPoint m 5 t) = runAffine m 5 t
    have he : runPoint m 5 t = runAffine m 5 t := by simp [runPoint, runCorrection]
    rw [he]
    apply lForward_completed_fixed
    norm_num [runAffine, width]
    linarith
  · change lForward m (runPoint m 6 t) = runAffine m 6 t
    have he : runPoint m 6 t = runAffine m 6 t := by simp [runPoint, runCorrection]
    rw [he]
    apply lForward_outer_fixed
    norm_num [radiusSquared, lAxisShift, runAffine]
  · change lForward m (runPoint m 7 t) = runAffine m 7 t
    norm_num [runAffine, cutAxis] at hx
    linarith
  · change lForward m (runPoint m 8 t) = runAffine m 8 t
    have hhi := ht.2
    norm_num [runInterval, runEnd] at hhi
    norm_num [runAffine, cutAxis] at hx
    linarith

theorem kForward_corner_left (m : ℕ) (i : Fin 8) (t : ℝ) (ht : t ∈ cornerInterval m i)
    (hx : cornerCurve m i t 0 < cutAxis m + 1) : kForward m (cornerCurve m i t) = cornerCurve m i t := by
  have hb := (DoubleTwistRegions.mem_cornerCube_iff m i _).mp (cornerCurve_mem_cornerCube m i t ht) 0
  have hi : i = 2 ∨ i = 3 ∨ i = 6 ∨ i = 7 := by
    fin_cases i <;> norm_num [cornerPoint, radius, cutAxis] at hb hx ⊢ <;> linarith [width_ge_two m]
  exact kForward_leftCorner m i t ht hi

theorem lForward_corner_right (m : ℕ) (i : Fin 8) (t : ℝ) (ht : t ∈ cornerInterval m i)
    (hx : cutAxis m - 1 < cornerCurve m i t 0) : lForward m (cornerCurve m i t) = cornerCurve m i t := by
  have hb := (DoubleTwistRegions.mem_cornerCube_iff m i _).mp (cornerCurve_mem_cornerCube m i t ht) 0
  have hi : i = 0 ∨ i = 1 ∨ i = 4 ∨ i = 5 := by
    fin_cases i <;> norm_num [cornerPoint, radius, cutAxis] at hb hx ⊢ <;> linarith [width_ge_two m]
  exact lForward_rightCorner m i t ht hi

/-- All seventeen actual pieces, including the source seam endpoint, obey the
literal left-side original untwist-to-baseline equality. -/
theorem kForward_rawCurve_left (m : ℕ) (t : ℝ) (ht : t ∈ Icc 0 (period m))
    (hx : rawCurve m t 0 < cutAxis m + 1) : kForward m (rawCurve m t) = baseline m t := by
  rcases source_interval_cover_closed m t ht with ⟨r, hr⟩ | ⟨i, hi⟩
  · rw [rawCurve_eq_runPoint m r t hr] at hx ⊢
    rw [baseline_eq_runAffine m r t hr]
    exact kForward_runPoint_left m r t hr hx
  · rw [rawCurve_eq_cornerCurve m i t hi] at hx ⊢
    rw [baseline_eq_corner m i t hi]
    exact kForward_corner_left m i t hi hx

theorem lForward_rawCurve_right (m : ℕ) (t : ℝ) (ht : t ∈ Icc 0 (period m))
    (hx : cutAxis m - 1 < rawCurve m t 0) : lForward m (rawCurve m t) = baseline m t := by
  rcases source_interval_cover_closed m t ht with ⟨r, hr⟩ | ⟨i, hi⟩
  · rw [rawCurve_eq_runPoint m r t hr] at hx ⊢
    rw [baseline_eq_runAffine m r t hr]
    exact lForward_runPoint_right m r t hr hx
  · rw [rawCurve_eq_cornerCurve m i t hi] at hx ⊢
    rw [baseline_eq_corner m i t hi]
    exact lForward_corner_right m i t hi hx


/-- Both closed source representatives of the actual knot seam agree. -/
theorem rawCurve_period_endpoint (m : ℕ) : rawCurve m (period m) = rawCurve m 0 := by
  have h0 : (0 : ℝ) ∈ Ioo (-radius) radius := by
    constructor <;> linarith [radius_pos]
  simpa only [zero_add] using rawCurve_seam m 0 h0

/-- The literal actual Circle image is exactly the actual closed source image. -/
theorem circleImage_eq_rawImage (m : ℕ) :
    range (circleCurve m) = rawCurve m '' Icc 0 (period m) := by
  ext p
  constructor
  · rintro ⟨z, rfl⟩
    obtain ⟨t, htz⟩ := PeriodicCircleCurve.scaled_exp_surjective (period_pos m) z
    let s := toIcoMod (period_pos m) 0 t
    have hs : s ∈ Ico 0 (period m) := by
      simpa only [zero_add] using toIcoMod_mem_Ico (period_pos m) 0 t
    have he : circleCurve m z = rawCurve m s := by
      rw [← htz, circleCurve, PeriodicCircleCurve.descend_scaled_exp]
      rfl
    exact ⟨s, ⟨hs.1, hs.2.le⟩, he.symm⟩
  · rintro ⟨t, ht, rfl⟩
    by_cases htp : t < period m
    · exact ⟨Circle.exp (2 * Real.pi / period m * t), circleCurve_scaled_exp m t ⟨ht.1, htp⟩⟩
    · have he : t = period m := le_antisymm ht.2 (le_of_not_gt htp)
      subst t
      refine ⟨Circle.exp (2 * Real.pi / period m * 0), ?_⟩
      exact (circleCurve_scaled_exp m 0 ⟨le_rfl, period_pos m⟩).trans (rawCurve_period_endpoint m).symm

/-- Actual point membership equivalence on the complete left halfspace. -/
theorem kForward_mem_baselineImage_iff (m : ℕ) (p : Space) (hp : p 0 < cutAxis m + 1) :
    kForward m p ∈ baselineImage m ↔ p ∈ range (circleCurve m) := by
  constructor
  · rintro ⟨t, ht, he⟩
    have hraw : rawCurve m t 0 < cutAxis m + 1 := by
      rw [rawCurve_axial]
      have hx := congrFun he 0
      rw [kForward_axial] at hx
      rwa [hx]
    have hsame : rawCurve m t = p := by
      apply (kUntwist m).injective
      exact (kForward_rawCurve_left m t ht hraw).trans he
    rw [circleImage_eq_rawImage]
    exact ⟨t, ht, hsame⟩
  · intro h
    rw [circleImage_eq_rawImage] at h
    obtain ⟨t, ht, he⟩ := h
    refine ⟨t, ht, ?_⟩
    have hraw : rawCurve m t 0 < cutAxis m + 1 := by rwa [he]
    exact ((kForward_rawCurve_left m t ht hraw).symm.trans (congrArg (kForward m) he))

/-- Actual point membership equivalence on the complete right halfspace. -/
theorem lForward_mem_baselineImage_iff (m : ℕ) (p : Space) (hp : cutAxis m - 1 < p 0) :
    lForward m p ∈ baselineImage m ↔ p ∈ range (circleCurve m) := by
  constructor
  · rintro ⟨t, ht, he⟩
    have hraw : cutAxis m - 1 < rawCurve m t 0 := by
      rw [rawCurve_axial]
      have hx := congrFun he 0
      rw [lForward_axial] at hx
      rwa [hx]
    have hsame : rawCurve m t = p := by
      apply (lUntwist m).injective
      exact (lForward_rawCurve_right m t ht hraw).trans he
    rw [circleImage_eq_rawImage]
    exact ⟨t, ht, hsame⟩
  · intro h
    rw [circleImage_eq_rawImage] at h
    obtain ⟨t, ht, he⟩ := h
    refine ⟨t, ht, ?_⟩
    have hraw : cutAxis m - 1 < rawCurve m t 0 := by rwa [he]
    exact ((lForward_rawCurve_right m t ht hraw).symm.trans (congrArg (lForward m) he))

def leftHalfspace (m : ℕ) : Set Space := {p | p 0 < cutAxis m + 1}
def rightHalfspace (m : ℕ) : Set Space := {p | cutAxis m - 1 < p 0}

/-- Whole restricted knot-image equality under the actual original K homeomorphism. -/
theorem kUntwist_left_image (m : ℕ) :
    kUntwist m '' (range (circleCurve m) ∩ leftHalfspace m) = baselineImage m ∩ leftHalfspace m := by
  ext q
  constructor
  · rintro ⟨p, ⟨hp, hx⟩, rfl⟩
    exact ⟨(kForward_mem_baselineImage_iff m p hx).mpr hp, by simpa [leftHalfspace] using hx⟩
  · rintro ⟨hq, hx⟩
    have hp : kInverse m q 0 < cutAxis m + 1 := by simpa [leftHalfspace] using hx
    refine ⟨kInverse m q, ⟨?_, hp⟩, ?_⟩
    · apply (kForward_mem_baselineImage_iff m _ hp).mp
      simpa only [kForward_inverse] using hq
    · exact kForward_inverse m q

/-- Whole restricted knot-image equality under the actual completed-end L homeomorphism. -/
theorem lUntwist_right_image (m : ℕ) :
    lUntwist m '' (range (circleCurve m) ∩ rightHalfspace m) = baselineImage m ∩ rightHalfspace m := by
  ext q
  constructor
  · rintro ⟨p, ⟨hp, hx⟩, rfl⟩
    exact ⟨(lForward_mem_baselineImage_iff m p hx).mpr hp, by simpa [rightHalfspace] using hx⟩
  · rintro ⟨hq, hx⟩
    have hp : cutAxis m - 1 < lInverse m q 0 := by simpa [rightHalfspace] using hx
    refine ⟨lInverse m q, ⟨?_, hp⟩, ?_⟩
    · apply (lForward_mem_baselineImage_iff m _ hp).mp
      simpa only [lForward_inverse] using hq
    · exact lForward_inverse m q

theorem baseline_cutClock (m : ℕ) (j : Fin 4) : baseline m (cutClock m j) = cutPoint m j := by
  have ht := cutClock_mem_Ico m j
  have he := kForward_rawCurve_left m (cutClock m j) ⟨ht.1, ht.2.le⟩ (by
    rw [rawCurve_cutClock]
    simp only [cutPoint, Matrix.cons_val_zero]
    linarith)
  rw [rawCurve_cutClock, kForward_cutPoint] at he
  exact he.symm

/-- Actual punctures are also literal points of the planar target. -/
theorem cutPoint_mem_baselineImage (m : ℕ) (j : Fin 4) : cutPoint m j ∈ baselineImage m :=
  ⟨cutClock m j, ⟨(cutClock_mem_Ico m j).1, (cutClock_mem_Ico m j).2.le⟩, baseline_cutClock m j⟩

/-- The actual planar target meets the exact cut in the same four points. -/
theorem baseline_image_cut (m : ℕ) :
    baselineImage m ∩ cutPlane m = range (cutPoint m) := by
  ext q
  constructor
  · rintro ⟨hq, hcut⟩
    have hx : kInverse m q 0 = cutAxis m := by simpa [cutPlane] using hcut
    have hleft : kInverse m q 0 < cutAxis m + 1 := by rw [hx]; linarith
    have hraw : kInverse m q ∈ range (circleCurve m) := by
      apply (kForward_mem_baselineImage_iff m _ hleft).mp
      simpa only [kForward_inverse] using hq
    have hplane : kInverse m q ∈ cutPlane m := hx
    have hmem : kInverse m q ∈ range (circleCurve m) ∩ cutPlane m := ⟨hraw, hplane⟩
    rw [circle_image_cut] at hmem
    obtain ⟨j, hj⟩ := hmem
    refine ⟨j, ?_⟩
    have he := congrArg (kForward m) hj
    simpa only [kForward_cutPoint, kForward_inverse] using he
  · rintro ⟨j, rfl⟩
    exact ⟨cutPoint_mem_baselineImage m j, by simp [cutPlane, cutPoint]⟩

abbrev PlanarComplement (m : ℕ) := ↥((baselineImage m)ᶜ)

theorem planarComplement_isOpen (m : ℕ) : IsOpen ((baselineImage m)ᶜ) :=
  (baselineImage_isClosed m).isOpen_compl

def leftPlanarRegion (m : ℕ) : Set (PlanarComplement m) := {p | p.val 0 < cutAxis m + 1}
def rightPlanarRegion (m : ℕ) : Set (PlanarComplement m) := {p | cutAxis m - 1 < p.val 0}
abbrev LeftFactor (m : ℕ) := ↥(DoubleTwistComplementCover.leftRegion m)
abbrev RightFactor (m : ℕ) := ↥(DoubleTwistComplementCover.rightRegion m)
abbrev LeftPlanarFactor (m : ℕ) := ↥(leftPlanarRegion m)
abbrev RightPlanarFactor (m : ℕ) := ↥(rightPlanarRegion m)

/-- Actual K forward map between the literal complement subtypes. -/
def leftFactorForward (m : ℕ) (p : LeftFactor m) : LeftPlanarFactor m :=
  ⟨⟨kForward m p.val.val, by
      intro h
      exact p.val.property ((kForward_mem_baselineImage_iff m p.val.val p.property).mp h)⟩,
    by
      change kForward m p.val.val 0 < cutAxis m + 1
      rw [kForward_axial]
      exact p.property⟩

def rightFactorForward (m : ℕ) (p : RightFactor m) : RightPlanarFactor m :=
  ⟨⟨lForward m p.val.val, by
      intro h
      exact p.val.property ((lForward_mem_baselineImage_iff m p.val.val p.property).mp h)⟩,
    by
      change cutAxis m - 1 < lForward m p.val.val 0
      rw [lForward_axial]
      exact p.property⟩

/-- Actual inverse coordinates prove avoidance of the original knot image. -/
def leftFactorInverse (m : ℕ) (q : LeftPlanarFactor m) : LeftFactor m :=
  ⟨⟨kInverse m q.val.val, by
      intro h
      have hx : kInverse m q.val.val 0 < cutAxis m + 1 := by
        rw [kInverse_axial]
        exact q.property
      have hm := (kForward_mem_baselineImage_iff m _ hx).mpr h
      rw [kForward_inverse] at hm
      exact q.val.property hm⟩,
    by
      change kInverse m q.val.val 0 < cutAxis m + 1
      rw [kInverse_axial]
      exact q.property⟩

def rightFactorInverse (m : ℕ) (q : RightPlanarFactor m) : RightFactor m :=
  ⟨⟨lInverse m q.val.val, by
      intro h
      have hx : cutAxis m - 1 < lInverse m q.val.val 0 := by
        rw [lInverse_axial]
        exact q.property
      have hm := (lForward_mem_baselineImage_iff m _ hx).mpr h
      rw [lForward_inverse] at hm
      exact q.val.property hm⟩,
    by
      change cutAxis m - 1 < lInverse m q.val.val 0
      rw [lInverse_axial]
      exact q.property⟩

theorem leftFactorForward_continuous (m : ℕ) : Continuous (leftFactorForward m) := by
  apply Continuous.subtype_mk
  apply Continuous.subtype_mk
  exact (kUntwist m).continuous.comp (continuous_subtype_val.comp continuous_subtype_val)

theorem rightFactorForward_continuous (m : ℕ) : Continuous (rightFactorForward m) := by
  apply Continuous.subtype_mk
  apply Continuous.subtype_mk
  exact (lUntwist m).continuous.comp (continuous_subtype_val.comp continuous_subtype_val)

theorem leftFactorInverse_continuous (m : ℕ) : Continuous (leftFactorInverse m) := by
  apply Continuous.subtype_mk
  apply Continuous.subtype_mk
  exact (kUntwist m).symm.continuous.comp (continuous_subtype_val.comp continuous_subtype_val)

theorem rightFactorInverse_continuous (m : ℕ) : Continuous (rightFactorInverse m) := by
  apply Continuous.subtype_mk
  apply Continuous.subtype_mk
  exact (lUntwist m).symm.continuous.comp (continuous_subtype_val.comp continuous_subtype_val)

/-- The whole actual spatial left factor is homeomorphic to its literal planar
cap complement. This asserts no free-group classification of that complement. -/
def leftUntwistHomeomorph (m : ℕ) : LeftFactor m ≃ₜ LeftPlanarFactor m where
  toFun := leftFactorForward m
  invFun := leftFactorInverse m
  left_inv p := by
    apply Subtype.ext
    apply Subtype.ext
    exact kInverse_forward m p.val.val
  right_inv q := by
    apply Subtype.ext
    apply Subtype.ext
    exact kForward_inverse m q.val.val
  continuous_toFun := leftFactorForward_continuous m
  continuous_invFun := leftFactorInverse_continuous m

/-- The actual spatial right factor has the completed-normalized actual planar
cap complement as its literal homeomorphic target. -/
def rightUntwistHomeomorph (m : ℕ) : RightFactor m ≃ₜ RightPlanarFactor m where
  toFun := rightFactorForward m
  invFun := rightFactorInverse m
  left_inv p := by
    apply Subtype.ext
    apply Subtype.ext
    exact lInverse_forward m p.val.val
  right_inv q := by
    apply Subtype.ext
    apply Subtype.ext
    exact lForward_inverse m q.val.val
  continuous_toFun := rightFactorForward_continuous m
  continuous_invFun := rightFactorInverse_continuous m

theorem leftPlanarRegion_isOpen (m : ℕ) : IsOpen (leftPlanarRegion m) :=
  isOpen_lt ((continuous_apply 0).comp continuous_subtype_val) continuous_const

theorem rightPlanarRegion_isOpen (m : ℕ) : IsOpen (rightPlanarRegion m) :=
  isOpen_lt continuous_const ((continuous_apply 0).comp continuous_subtype_val)

/-- Actual original and actual planar basepoints have the same spatial coordinates. -/
def leftBasePoint (m : ℕ) : LeftFactor m :=
  ⟨coverBasePoint m, (coverBasePoint_mem_intersection m).1⟩
def rightBasePoint (m : ℕ) : RightFactor m :=
  ⟨coverBasePoint m, (coverBasePoint_mem_intersection m).2⟩

theorem cutBaseSpace_not_mem_baselineImage (m : ℕ) : cutBaseSpace m ∉ baselineImage m := by
  intro h
  have hz := baselineImage_planar m (cutBaseSpace m) h
  norm_num [cutBaseSpace] at hz

def planarBasePoint (m : ℕ) : PlanarComplement m :=
  ⟨cutBaseSpace m, cutBaseSpace_not_mem_baselineImage m⟩

theorem planarBasePoint_mem_regions (m : ℕ) :
    planarBasePoint m ∈ leftPlanarRegion m ∩ rightPlanarRegion m := by
  constructor
  · change cutAxis m < cutAxis m + 1
    linarith
  · change cutAxis m - 1 < cutAxis m
    linarith

def leftPlanarBasePoint (m : ℕ) : LeftPlanarFactor m :=
  ⟨planarBasePoint m, (planarBasePoint_mem_regions m).1⟩
def rightPlanarBasePoint (m : ℕ) : RightPlanarFactor m :=
  ⟨planarBasePoint m, (planarBasePoint_mem_regions m).2⟩

@[simp] theorem leftUntwistHomeomorph_basePoint (m : ℕ) :
    leftUntwistHomeomorph m (leftBasePoint m) = leftPlanarBasePoint m := by
  apply Subtype.ext
  apply Subtype.ext
  exact kForward_cutBaseSpace m

@[simp] theorem rightUntwistHomeomorph_basePoint (m : ℕ) :
    rightUntwistHomeomorph m (rightBasePoint m) = rightPlanarBasePoint m := by
  apply Subtype.ext
  apply Subtype.ext
  exact lForward_cutBaseSpace m

/-- Actual cut-plane inclusions into the original spatial factors. -/
def leftCutInclusion (m : ℕ) : C(DoubleTwistOverlapRetraction.PuncturedPlane, LeftFactor m) :=
  ⟨fun p => ⟨(DoubleTwistOverlapRetraction.planeInclusion m p).val,
    (DoubleTwistOverlapRetraction.planeInclusion m p).property.1⟩, by
    apply Continuous.subtype_mk
    exact continuous_subtype_val.comp (DoubleTwistOverlapRetraction.planeInclusion m).continuous⟩

def rightCutInclusion (m : ℕ) : C(DoubleTwistOverlapRetraction.PuncturedPlane, RightFactor m) :=
  ⟨fun p => ⟨(DoubleTwistOverlapRetraction.planeInclusion m p).val,
    (DoubleTwistOverlapRetraction.planeInclusion m p).property.2⟩, by
    apply Continuous.subtype_mk
    exact continuous_subtype_val.comp (DoubleTwistOverlapRetraction.planeInclusion m).continuous⟩

@[simp] theorem leftCutInclusion_basePoint (m : ℕ) :
    leftCutInclusion m DoubleTwistOverlapRetraction.planeBasePoint = leftBasePoint m := by
  apply Subtype.ext
  change (DoubleTwistOverlapRetraction.planeInclusion m DoubleTwistOverlapRetraction.planeBasePoint).val = _
  rw [DoubleTwistOverlapRetraction.planeInclusion_basePoint]
  rfl

@[simp] theorem rightCutInclusion_basePoint (m : ℕ) :
    rightCutInclusion m DoubleTwistOverlapRetraction.planeBasePoint = rightBasePoint m := by
  apply Subtype.ext
  change (DoubleTwistOverlapRetraction.planeInclusion m DoubleTwistOverlapRetraction.planeBasePoint).val = _
  rw [DoubleTwistOverlapRetraction.planeInclusion_basePoint]
  rfl

/-- Target cut maps are actual compositions with the actual factor homeomorphisms. -/
def leftUntwistedCutMap (m : ℕ) : C(DoubleTwistOverlapRetraction.PuncturedPlane, LeftPlanarFactor m) :=
  (leftUntwistHomeomorph m : C(LeftFactor m, LeftPlanarFactor m)).comp (leftCutInclusion m)

def rightUntwistedCutMap (m : ℕ) : C(DoubleTwistOverlapRetraction.PuncturedPlane, RightPlanarFactor m) :=
  (rightUntwistHomeomorph m : C(RightFactor m, RightPlanarFactor m)).comp (rightCutInclusion m)

@[simp] theorem leftUntwistedCutMap_basePoint (m : ℕ) :
    leftUntwistedCutMap m DoubleTwistOverlapRetraction.planeBasePoint = leftPlanarBasePoint m := by
  change leftUntwistHomeomorph m (leftCutInclusion m _) = _
  rw [leftCutInclusion_basePoint, leftUntwistHomeomorph_basePoint]

@[simp] theorem rightUntwistedCutMap_basePoint (m : ℕ) :
    rightUntwistedCutMap m DoubleTwistOverlapRetraction.planeBasePoint = rightPlanarBasePoint m := by
  change rightUntwistHomeomorph m (rightCutInclusion m _) = _
  rw [rightCutInclusion_basePoint, rightUntwistHomeomorph_basePoint]

/-- Exact spatial naturality with the retained actual K boundary rotation. -/
theorem leftUntwistedCutMap_coordinates (m : ℕ) (p : DoubleTwistOverlapRetraction.PuncturedPlane) :
    (leftUntwistedCutMap m p).val.val = cutSpace m (kBoundary m p.val) :=
  kForward_cut_formula m p.val

/-- Exact spatial naturality with the retained completed-normalized L boundary rotation. -/
theorem rightUntwistedCutMap_coordinates (m : ℕ) (p : DoubleTwistOverlapRetraction.PuncturedPlane) :
    (rightUntwistedCutMap m p).val.val = cutSpace m (lBoundary m p.val) :=
  lForward_cut_formula m p.val

/-- The actual original fixed K cut meridian paths have identical target paths. -/
theorem leftUntwistedCutMap_fixed_meridian (m : ℕ) (j : Fin 4) (hj : j = 0 ∨ j = 1) (t : unitInterval) :
    (leftUntwistedCutMap m (KnotHolonomy.Topology.FourPuncturedPlane.meridianLoop j t)).val.val =
      cutMeridianLoop m j t :=
  kForward_cutMeridianLoop m j hj t

theorem rightUntwistedCutMap_fixed_meridian (m : ℕ) (j : Fin 4) (hj : j = 0 ∨ j = 3) (t : unitInterval) :
    (rightUntwistedCutMap m (KnotHolonomy.Topology.FourPuncturedPlane.meridianLoop j t)).val.val =
      cutMeridianLoop m j t :=
  lForward_cutMeridianLoop m j hj t

private def basedHomeomorphGroupEquiv {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) (b : X) (c : Y) (hb : e b = c) : FundamentalGroup X b ≃* FundamentalGroup Y c := by
  let f : C(X, Y) := e
  let k : C(Y, X) := e.symm
  have hk : k c = b := by
    change e.symm c = b
    rw [← hb, Homeomorph.symm_apply_apply]
  refine KnotHolonomy.Topology.FourPuncturedPlaneBasedMaps.basedGroupEquiv b c f hb k hk ?_ ?_ ?_ ?_
  · exact
      { toFun := fun tp => tp.2
        continuous_toFun := continuous_snd
        map_zero_left := fun p => (e.symm_apply_apply p).symm
        map_one_left := fun _ => rfl }
  · exact
      { toFun := fun tp => tp.2
        continuous_toFun := continuous_snd
        map_zero_left := fun p => (e.apply_symm_apply p).symm
        map_one_left := fun _ => rfl }
  · intro t
    rfl
  · intro t
    rfl

/-- Actual based-group transport to the actual planar cap target, with no
free-group classification or generator word assumed. -/
def leftPlanarGroupEquiv (m : ℕ) : FundamentalGroup (LeftFactor m) (leftBasePoint m) ≃*
    FundamentalGroup (LeftPlanarFactor m) (leftPlanarBasePoint m) :=
  basedHomeomorphGroupEquiv (leftUntwistHomeomorph m) (leftBasePoint m) (leftPlanarBasePoint m)
    (leftUntwistHomeomorph_basePoint m)

def rightPlanarGroupEquiv (m : ℕ) : FundamentalGroup (RightFactor m) (rightBasePoint m) ≃*
    FundamentalGroup (RightPlanarFactor m) (rightPlanarBasePoint m) :=
  basedHomeomorphGroupEquiv (rightUntwistHomeomorph m) (rightBasePoint m) (rightPlanarBasePoint m)
    (rightUntwistHomeomorph_basePoint m)

theorem leftPlanarGroupEquiv_apply (m : ℕ) (p : FundamentalGroup (LeftFactor m) (leftBasePoint m)) :
    leftPlanarGroupEquiv m p = FundamentalGroup.mapOfEq
      (leftUntwistHomeomorph m : C(LeftFactor m, LeftPlanarFactor m)) (leftUntwistHomeomorph_basePoint m) p := rfl

theorem rightPlanarGroupEquiv_apply (m : ℕ) (p : FundamentalGroup (RightFactor m) (rightBasePoint m)) :
    rightPlanarGroupEquiv m p = FundamentalGroup.mapOfEq
      (rightUntwistHomeomorph m : C(RightFactor m, RightPlanarFactor m)) (rightUntwistHomeomorph_basePoint m) p := rfl

/-- The literal cut inclusion and actual target cut map commute at the based
fundamental-group level under the actual factor homeomorphism. -/
theorem leftBasedCutMap_naturality (m : ℕ) :
    (leftPlanarGroupEquiv m).toMonoidHom.comp
      (FundamentalGroup.mapOfEq (leftCutInclusion m) (leftCutInclusion_basePoint m)) =
      FundamentalGroup.mapOfEq (leftUntwistedCutMap m) (leftUntwistedCutMap_basePoint m) := by
  have he := KnotHolonomy.Topology.FourPuncturedPlaneBasedMaps.mapOfEq_comp
    DoubleTwistOverlapRetraction.planeBasePoint (leftBasePoint m) (leftCutInclusion m)
    (leftCutInclusion_basePoint m) (leftPlanarBasePoint m)
    (leftUntwistHomeomorph m : C(LeftFactor m, LeftPlanarFactor m)) (leftUntwistHomeomorph_basePoint m)
  exact he.symm

theorem rightBasedCutMap_naturality (m : ℕ) :
    (rightPlanarGroupEquiv m).toMonoidHom.comp
      (FundamentalGroup.mapOfEq (rightCutInclusion m) (rightCutInclusion_basePoint m)) =
      FundamentalGroup.mapOfEq (rightUntwistedCutMap m) (rightUntwistedCutMap_basePoint m) := by
  have he := KnotHolonomy.Topology.FourPuncturedPlaneBasedMaps.mapOfEq_comp
    DoubleTwistOverlapRetraction.planeBasePoint (rightBasePoint m) (rightCutInclusion m)
    (rightCutInclusion_basePoint m) (rightPlanarBasePoint m)
    (rightUntwistHomeomorph m : C(RightFactor m, RightPlanarFactor m)) (rightUntwistHomeomorph_basePoint m)
  exact he.symm
end KnotHolonomy.Family.DoubleTwistUntwistedFactorGeometry