import KnotHolonomy.Family.DoubleTwistKCancellation

/-!
# Actual L cap unwind on the entire closed double-twist curve

A compact axial rotation uses an integral lift of the full L phase. Its
left cutoff lies beyond the actual left cup. The radius core includes the
literal rounded cup, including its smoothing overshoot. The endpoint is
proved on every closed source point before an ambient equivalence is derived.
-/

noncomputable section
open Set Function Filter Topology Manifold
open scoped Manifold ContDiff BigOperators
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
namespace KnotHolonomy.Family.DoubleTwistLCapUnwind
open SmoothTwistBox DoubleTwistLayout DoubleTwistCurve DoubleTwistEmbedding
open DoubleTwistPieceData DoubleTwistIntervals DoubleTwistPieceSeparation
open DoubleTwistProjection DoubleTwistProjectionRegular DoubleTwistKCancellation
open TwistCancellationMotion
open KnotHolonomy.Unknotting KnotHolonomy.Unknotting.DiagramEquivalence
attribute [local instance] Classical.propDecidable

/-- The radial core includes the actual cup smoothing overshoot. -/
def capRadialCutoff (r : ℝ) : ℝ := 1 - Real.smoothTransition ((r - 2) / 2)

theorem capRadialCutoff_smooth : ContDiff ℝ ∞ capRadialCutoff := by
  unfold capRadialCutoff
  fun_prop

theorem capRadialCutoff_one {r : ℝ} (hr : r ≤ 2) : capRadialCutoff r = 1 := by
  rw [capRadialCutoff, Real.smoothTransition.zero_of_nonpos (by linarith)]
  ring

theorem capRadialCutoff_zero {r : ℝ} (hr : 4 ≤ r) : capRadialCutoff r = 0 := by
  rw [capRadialCutoff, Real.smoothTransition.one_of_one_le (by linarith)]
  ring

/-- The actual integer lift is zero on the right and a full integral turn on the left. -/
def liftedPhase (m : ℕ) (s : ℝ) : ℝ := fullPhase m s + 2 * Real.pi * (m : ℝ)

theorem liftedPhase_smooth (m : ℕ) : ContDiff ℝ ∞ (liftedPhase m) :=
  (pairPhase_smooth m (-1) (-1)).add contDiff_const

theorem liftedPhase_left (m : ℕ) {s : ℝ} (hs : s ≤ 0) :
    liftedPhase m s = 2 * Real.pi * (m : ℝ) := by
  rw [liftedPhase, fullPhase, pairPhase_left_collar m (-1) (-1) hs, zero_add]

theorem liftedPhase_right (m : ℕ) {s : ℝ} (hs : 2 * (m : ℝ) ≤ s) :
    liftedPhase m s = 0 := by
  rw [liftedPhase, fullPhase, pairPhase_right_collar m (-1) (-1) hs]
  ring

/-- In physical coordinates this cutoff is zero at x<=-4 and one at x>=-3. -/
def leftCutoff (m : ℕ) (s : ℝ) : ℝ := Real.smoothTransition (s + width m + 9)

theorem leftCutoff_smooth (m : ℕ) : ContDiff ℝ ∞ (leftCutoff m) := by
  unfold leftCutoff
  fun_prop

theorem leftCutoff_zero (m : ℕ) {s : ℝ} (hs : s ≤ -width m - 9) :
    leftCutoff m s = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)

theorem leftCutoff_one (m : ℕ) {s : ℝ} (hs : -width m - 8 ≤ s) :
    leftCutoff m s = 1 := Real.smoothTransition.one_of_one_le (by linarith)

/-- A literal compact rotation coefficient in local L coordinates. -/
def capAngle (m : ℕ) (t : ℝ) (p : Space) : ℝ :=
  -Real.smoothTransition t * leftCutoff m (p 0) * liftedPhase m (p 0) *
    capRadialCutoff (radiusSquared p)

theorem capAngle_joint_smooth (m : ℕ) :
    ContDiff ℝ ∞ (fun q : ℝ × Space => capAngle m q.1 q.2) := by
  have h₀ : ContDiff ℝ ∞ (fun q : ℝ × Space => q.2 0) := by fun_prop
  have hr : ContDiff ℝ ∞ (fun q : ℝ × Space => radiusSquared q.2) := by
    unfold radiusSquared
    fun_prop
  exact ((((Real.smoothTransition.contDiff.comp contDiff_fst).neg).mul
    ((leftCutoff_smooth m).comp h₀)).mul ((liftedPhase_smooth m).comp h₀)).mul
    (capRadialCutoff_smooth.comp hr)

theorem capAngle_rotate (m : ℕ) (t θ : ℝ) (p : Space) :
    capAngle m t (rotate θ p) = capAngle m t p := by
  simp only [capAngle, rotate_axial, radiusSquared_rotate]

def capForward (m : ℕ) (t : ℝ) (p : Space) : Space := rotate (capAngle m t p) p

def capInverse (m : ℕ) (t : ℝ) (p : Space) : Space := rotate (-capAngle m t p) p

theorem capInverse_forward (m : ℕ) (t : ℝ) (p : Space) :
    capInverse m t (capForward m t p) = p := by
  simp only [capInverse, capForward, capAngle_rotate]
  exact rotate_neg_rotate _ _

theorem capForward_inverse (m : ℕ) (t : ℝ) (p : Space) :
    capForward m t (capInverse m t p) = p := by
  simp only [capInverse, capForward, capAngle_rotate]
  simpa only [neg_neg] using rotate_neg_rotate (-capAngle m t p) p

theorem capForward_joint_smooth (m : ℕ) :
    ContDiff ℝ ∞ (fun q : ℝ × Space => capForward m q.1 q.2) :=
  rotate_joint_smooth.comp ((capAngle_joint_smooth m).prodMk contDiff_snd)

theorem capInverse_joint_smooth (m : ℕ) :
    ContDiff ℝ ∞ (fun q : ℝ × Space => capInverse m q.1 q.2) :=
  rotate_joint_smooth.comp ((capAngle_joint_smooth m).neg.prodMk contDiff_snd)

@[simp] theorem capForward_zero (m : ℕ) (p : Space) : capForward m 0 p = p := by
  simp [capForward, capAngle]

private theorem realTime_smooth :
    ContMDiff ((𝓡∂ 1).prod 𝓘(ℝ, Space)) 𝓘(ℝ, ℝ × Space) ∞
      (fun q : unitInterval × Space => ((q.1 : ℝ), q.2)) :=
  ((contMDiff_subtypeVal_Icc (x := 0) (y := 1)).comp contMDiff_fst).prodMk_space contMDiff_snd

def capTotalDiffeomorph (m : ℕ) :
    (unitInterval × Space) ≃ₘ⟮(𝓡∂ 1).prod 𝓘(ℝ, Space),
      (𝓡∂ 1).prod 𝓘(ℝ, Space)⟯ unitInterval × Space where
  toFun q := (q.1, capForward m (q.1 : ℝ) q.2)
  invFun q := (q.1, capInverse m (q.1 : ℝ) q.2)
  left_inv q := Prod.ext rfl (capInverse_forward m (q.1 : ℝ) q.2)
  right_inv q := Prod.ext rfl (capForward_inverse m (q.1 : ℝ) q.2)
  contMDiff_toFun := contMDiff_fst.prodMk
    ((capForward_joint_smooth m).contMDiff.comp realTime_smooth)
  contMDiff_invFun := contMDiff_fst.prodMk
    ((capInverse_joint_smooth m).contMDiff.comp realTime_smooth)

def capMotion (m : ℕ) : TauCeti.Diffeotopy 𝓘(ℝ, Space) ∞ Space where
  toDiffeomorph := capTotalDiffeomorph m
  fst_apply _ := rfl
  snd_apply_zero' p := capForward_zero m p

@[simp] theorem capMotion_apply (m : ℕ) (t : unitInterval) (p : Space) :
    capMotion m (t, p) = capForward m (t : ℝ) p := rfl

/-- A compact local support, proved from the actual cutoff formulas. -/
def capSupportBox (m : ℕ) : Set Space := Icc ![-width m - 9, -2, -2] ![2 * (m : ℝ), 2, 2]

theorem capSupportBox_isCompact (m : ℕ) : IsCompact (capSupportBox m) := isCompact_Icc

theorem capAngle_zero_off_support (m : ℕ) (t : ℝ) (p : Space)
    (hp : p ∉ capSupportBox m) : capAngle m t p = 0 := by
  by_cases hx : p 0 ∈ Icc (-width m - 9) (2 * (m : ℝ))
  · have hr : 4 ≤ radiusSquared p := by
      by_contra hn
      have hlt : p 1 ^ 2 + p 2 ^ 2 < 4 := not_le.mp hn
      apply hp
      constructor
      · intro i
        fin_cases i
        · exact hx.1
        · change -2 ≤ p 1
          nlinarith [sq_nonneg (p 2)]
        · change -2 ≤ p 2
          nlinarith [sq_nonneg (p 1)]
      · intro i
        fin_cases i
        · exact hx.2
        · change p 1 ≤ 2
          nlinarith [sq_nonneg (p 2)]
        · change p 2 ≤ 2
          nlinarith [sq_nonneg (p 1)]
    simp [capAngle, capRadialCutoff_zero hr]
  · simp only [mem_Icc, not_and_or, not_le] at hx
    rcases hx with hx | hx
    · simp [capAngle, leftCutoff_zero m hx.le]
    · simp [capAngle, liftedPhase_right m hx.le]

theorem capMotion_fixed_off_support (m : ℕ) (t : unitInterval) (p : Space)
    (hp : p ∉ capSupportBox m) : capMotion m (t, p) = p := by
  rw [capMotion_apply, capForward, capAngle_zero_off_support m (t : ℝ) p hp, rotate_zero]

def lCenter (m : ℕ) : Space := ![width m + 5, -2, 0]

def lTranslation (m : ℕ) : Space ≃ₘ[ℝ] Space where
  toFun := fun p => p + lCenter m
  invFun := fun p => p - lCenter m
  left_inv p := add_sub_cancel_right p (lCenter m)
  right_inv p := sub_add_cancel p (lCenter m)
  contMDiff_toFun := contMDiff_id.add contMDiff_const
  contMDiff_invFun := contMDiff_id.sub contMDiff_const

@[simp] theorem lTranslation_apply (m : ℕ) (p : Space) : lTranslation m p = p + lCenter m := rfl
@[simp] theorem lTranslation_symm_apply (m : ℕ) (p : Space) :
    (lTranslation m).symm p = p - lCenter m := rfl

def lMotion (m : ℕ) : TauCeti.Diffeotopy 𝓘(ℝ, Space) ∞ Space :=
  (capMotion m).transDiffeomorph (lTranslation m)

@[simp] theorem lMotion_apply (m : ℕ) (u : unitInterval) (p : Space) :
    lMotion m (u, p) = lTranslation m (capMotion m (u, (lTranslation m).symm p)) := rfl

def lSupport (m : ℕ) : Set Space := lTranslation m '' capSupportBox m

theorem lSupport_isCompact (m : ℕ) : IsCompact (lSupport m) :=
  (capSupportBox_isCompact m).image (lTranslation m).contMDiff.continuous

theorem lMotion_fixed_off_support (m : ℕ) (u : unitInterval) (p : Space)
    (hp : p ∉ lSupport m) : lMotion m (u, p) = p := by
  have hq : (lTranslation m).symm p ∉ capSupportBox m := by
    intro hq
    apply hp
    exact ⟨(lTranslation m).symm p, hq, (lTranslation m).apply_symm_apply p⟩
  rw [lMotion_apply, capMotion_fixed_off_support m u _ hq]
  exact (lTranslation m).apply_symm_apply p

/-- Integral rotations fix every actual point, including the rounded cup. -/
theorem rotate_neg_total (m : ℕ) (p : Space) : rotate (-(2 * Real.pi * (m : ℝ))) p = p := by
  have he : 2 * Real.pi * (m : ℝ) = (m : ℝ) * (2 * Real.pi) := by ring
  have hs : Real.sin ((m : ℝ) * (2 * Real.pi)) = 0 := by
    simpa only [zero_add, Real.sin_zero] using Real.sin_add_nat_mul_two_pi 0 m
  ext i
  fin_cases i <;> simp [rotate, he, Real.cos_nat_mul_two_pi, hs]

/-- Exact endpoint action on every actual full L strand with its true label. -/
theorem lMotion_final_strand (m : ℕ) (i : Fin 2) (s : ℝ) (hs : -width m - 8 ≤ s) :
    (lMotion m).final (lCenter m + strand (fullPhase m) i s) = lCenter m + straight i s := by
  rw [TauCeti.Diffeotopy.final_apply, lMotion_apply, lTranslation_symm_apply]
  have he : lCenter m + strand (fullPhase m) i s - lCenter m = strand (fullPhase m) i s := by abel
  rw [he, capMotion_apply, capForward]
  change lTranslation m (rotate (capAngle m 1 (strand (fullPhase m) i s)) (strand (fullPhase m) i s)) = _
  have hr : radiusSquared (strand (fullPhase m) i s) = 1 := strand_radius _ _ _
  have ha : capAngle m 1 (strand (fullPhase m) i s) = -liftedPhase m s := by
    simp [capAngle, strand_axial, hr, leftCutoff_one m hs,
      capRadialCutoff_one (by norm_num : (1 : ℝ) ≤ 2)]
  rw [ha, rotate_strand, lTranslation_apply]
  have hp : fullPhase m s + -liftedPhase m s = -(2 * Real.pi * (m : ℝ)) := by
    unfold liftedPhase
    ring
  have hc : strand (fun u => fullPhase m u + -liftedPhase m s) i s = straight i s := by
    have hr := rotate_neg_total m (strand (fun _ => 0) i s)
    rw [rotate_strand] at hr
    simpa [strand, straight, hp] using hr
  rw [hc]
  exact add_comm _ _

/-- Points to the right of the actual full L cells are fixed at every time. -/
theorem lMotion_fixed_right (m : ℕ) (u : unitInterval) (p : Space)
    (hx : 2 * width m + 3 ≤ p 0) : lMotion m (u, p) = p := by
  rw [lMotion_apply, capMotion_apply, capForward]
  have hs : 2 * (m : ℝ) ≤ ((lTranslation m).symm p) 0 := by
    change 2 * (m : ℝ) ≤ p 0 - (width m + 5)
    dsimp [width] at hx ⊢
    linarith
  have ha : capAngle m (u : ℝ) ((lTranslation m).symm p) = 0 := by
    simp only [capAngle, liftedPhase_right m hs, mul_zero, zero_mul]
  rw [ha, rotate_zero]
  exact (lTranslation m).apply_symm_apply p

/-- The actual distant outer return is fixed at every time by radial support. -/
theorem lMotion_fixed_outer (m : ℕ) (u : unitInterval) (p : Space)
    (hr : 4 ≤ radiusSquared (p - lCenter m)) : lMotion m (u, p) = p := by
  rw [lMotion_apply, capMotion_apply, capForward]
  have ha : capAngle m (u : ℝ) ((lTranslation m).symm p) = 0 := by
    simp [capAngle, lTranslation_symm_apply, capRadialCutoff_zero hr]
  rw [ha, rotate_zero]
  exact (lTranslation m).apply_symm_apply p

/-- The whole left cup is fixed at the endpoint by a genuine integral rotation.
The bounds include its actual rounded-corner overshoot. -/
theorem lMotion_final_fixed_cup (m : ℕ) (p : Space) (hx : -3 ≤ p 0)
    (hx' : p 0 ≤ width m + 5) (hr : radiusSquared (p - lCenter m) ≤ 2) :
    (lMotion m).final p = p := by
  rw [TauCeti.Diffeotopy.final_apply, lMotion_apply, capMotion_apply, capForward]
  have hs : ((lTranslation m).symm p) 0 ≤ 0 := by
    change p 0 - (width m + 5) ≤ 0
    linarith
  have hl : -width m - 8 ≤ ((lTranslation m).symm p) 0 := by
    change -width m - 8 ≤ p 0 - (width m + 5)
    linarith
  change lTranslation m (rotate (capAngle m 1 ((lTranslation m).symm p)) ((lTranslation m).symm p)) = p
  have hrad : capRadialCutoff (radiusSquared ((lTranslation m).symm p)) = 1 := capRadialCutoff_one hr
  have ha : capAngle m 1 ((lTranslation m).symm p) = -(2 * Real.pi * (m : ℝ)) := by
    simp only [capAngle, liftedPhase_left m hs, leftCutoff_one m hl, hrad]
    simp
  rw [ha, rotate_neg_total]
  exact (lTranslation m).apply_symm_apply p

/-- The independently defined endpoint is the literal original rounded polygon. -/
def baselineCurve (m : ℕ) : Circle → Space :=
  PeriodicCircleCurve.descend (period_pos m)
    (PeriodicCircleCurve.periodize_periodic (period_pos m) (baseline m))

theorem baselineCurve_scaled_exp (m : ℕ) (t : ℝ) (ht : t ∈ Ico 0 (period m)) :
    baselineCurve m (Circle.exp (2 * Real.pi / period m * t)) = baseline m t := by
  rw [baselineCurve, PeriodicCircleCurve.descend_scaled_exp]
  exact PeriodicCircleCurve.periodize_eq_on_Ico (period_pos m) (baseline m) ht

/-- The actual rounded polygon has the exact straight full-box source formulas. -/
theorem baseline_box_source (m : ℕ) (b : Fin 4) (t : ℝ)
    (ht : t ∈ Icc (boxStart m b) (boxStart m b + width m)) :
    baseline m t = boxTranslation m b + straight (boxLabel b) (boxParameter m b t) := by
  rw [DoubleTwistPieceEvaluations.baseline_eq_runAffine m (boxRun b) t (box_source_mem_run m b t ht)]
  fin_cases b <;> ext a <;> fin_cases a <;>
    norm_num [boxRun, boxTranslation, boxLabel, boxParameter, boxPhaseStart,
      boxOrientation, boxStart, runAffine, straight, strandSign] <;> ring

/-- Removing the K corrections leaves the polygon off the two entire L boxes. -/
theorem straightRaw_off_l (m : ℕ) (t : ℝ)
    (h1 : t ∉ Icc (boxStart m 1) (boxStart m 1 + width m))
    (h3 : t ∉ Icc (boxStart m 3) (boxStart m 3 + width m)) :
    straightRaw m t = baseline m t := by
  rw [straightRaw_eq_baseline_L]
  have hz1 := correction_zero_collar m 0 _ (boxParameter_collar_of_not_mem m 1 t h1)
  have hz3 := correction_zero_collar m 1 _ (boxParameter_collar_of_not_mem m 3 t h3)
  rw [hz1, hz3, add_zero, add_zero]

/-- Literal run and corner bounds exhaust the fixed endpoint regions outside L.
The cup core is proved from the actual corner cubes, rather than assumed. -/
theorem baseline_off_l_geometry (m : ℕ) (t : ℝ) (ht : t ∈ Ico 0 (period m))
    (h1 : t ∉ Icc (boxStart m 1) (boxStart m 1 + width m))
    (h3 : t ∉ Icc (boxStart m 3) (boxStart m 3 + width m)) :
    (2 * width m + 3 ≤ baseline m t 0) ∨
    (4 ≤ radiusSquared (baseline m t - lCenter m)) ∨
    (-3 ≤ baseline m t 0 ∧ baseline m t 0 ≤ width m + 5 ∧
      radiusSquared (baseline m t - lCenter m) ≤ 2) := by
  have hm := Nat.cast_nonneg (α := ℝ) m
  have hA := width_ge_two m
  rcases source_interval_cover m t ht with ⟨r, hr⟩ | ⟨i, hi⟩
  · rw [DoubleTwistPieceEvaluations.baseline_eq_runAffine m r t hr]
    fin_cases r
    · right; left
      norm_num [radiusSquared, runAffine, lCenter]
    · left
      norm_num [runAffine]
    · simp only [mem_Icc, not_and_or, not_le] at h1
      norm_num [boxStart] at h1
      rcases h1 with h1 | h1
      · left
        norm_num [runAffine]
        linarith
      · right; right
        norm_num [runAffine, radiusSquared, lCenter]
        norm_num [runInterval, runStart, runEnd, cornerStart, cornerEnd, cornerTime, radius] at hr
        constructor <;> linarith [hr.1, hr.2]
    · right; right
      norm_num [runAffine, radiusSquared, lCenter]
      norm_num [runInterval, runStart, runEnd, cornerStart, cornerEnd, cornerTime, radius] at hr
      constructor
      · linarith
      · nlinarith [hr.1, hr.2]
    · simp only [mem_Icc, not_and_or, not_le] at h3
      norm_num [boxStart] at h3
      rcases h3 with h3 | h3
      · right; right
        norm_num [runAffine, radiusSquared, lCenter]
        norm_num [runInterval, runStart, runEnd, cornerStart, cornerEnd, cornerTime, radius] at hr
        constructor <;> linarith [hr.1, hr.2]
      · left
        norm_num [runAffine]
        linarith
    · left
      norm_num [runAffine]
    · right; left
      norm_num [runAffine, radiusSquared, lCenter]
    · right; left
      norm_num [runAffine, radiusSquared, lCenter]
      norm_num [runInterval, runStart, runEnd, cornerStart, cornerEnd, cornerTime, radius] at hr
      nlinarith [hr.1, hr.2]
    · right; left
      norm_num [runAffine, radiusSquared, lCenter]
  · have he : baseline m t = cornerCurve m i t := DoubleTwistPieceEvaluations.baseline_eq_corner m i t hi
    rw [he]
    have hx := (DoubleTwistRegions.mem_cornerCube_iff m i _).mp (cornerCurve_mem_cornerCube m i t hi) 0
    have hy := (DoubleTwistRegions.mem_cornerCube_iff m i _).mp (cornerCurve_mem_cornerCube m i t hi) 1
    have hz := cornerCurve_height_zero m i t
    fin_cases i
    · left
      change 2 * width m + 3 ≤ cornerCurve m 0 t 0
      norm_num [cornerPoint, radius] at hx
      linarith [hx.1]
    · left
      change 2 * width m + 3 ≤ cornerCurve m 1 t 0
      norm_num [cornerPoint, radius] at hx
      linarith [hx.1]
    · right; right
      change -3 ≤ cornerCurve m 2 t 0 ∧ cornerCurve m 2 t 0 ≤ width m + 5 ∧
        radiusSquared (cornerCurve m 2 t - lCenter m) ≤ 2
      change cornerCurve m 2 t 2 = 0 at hz
      norm_num [cornerPoint, radius] at hx hy
      refine ⟨by linarith [hx.1], by linarith [hx.2], ?_⟩
      change (cornerCurve m 2 t 1 - -2) ^ 2 + (cornerCurve m 2 t 2 - 0) ^ 2 ≤ 2
      rw [hz]
      nlinarith [mul_nonneg (by linarith [hy.1] : 0 ≤ cornerCurve m 2 t 1 + 5 / 4)
        (by linarith [hy.2] : 0 ≤ -3 / 4 - cornerCurve m 2 t 1)]
    · right; right
      change -3 ≤ cornerCurve m 3 t 0 ∧ cornerCurve m 3 t 0 ≤ width m + 5 ∧
        radiusSquared (cornerCurve m 3 t - lCenter m) ≤ 2
      change cornerCurve m 3 t 2 = 0 at hz
      norm_num [cornerPoint, radius] at hx hy
      refine ⟨by linarith [hx.1], by linarith [hx.2], ?_⟩
      change (cornerCurve m 3 t 1 - -2) ^ 2 + (cornerCurve m 3 t 2 - 0) ^ 2 ≤ 2
      rw [hz]
      nlinarith [mul_nonneg (by linarith [hy.1] : 0 ≤ cornerCurve m 3 t 1 + 13 / 4)
        (by linarith [hy.2] : 0 ≤ -11 / 4 - cornerCurve m 3 t 1)]
    · left
      change 2 * width m + 3 ≤ cornerCurve m 4 t 0
      norm_num [cornerPoint, radius] at hx
      linarith [hx.1]
    · left
      change 2 * width m + 3 ≤ cornerCurve m 5 t 0
      norm_num [cornerPoint, radius] at hx
      linarith [hx.1]
    · right; left
      norm_num [cornerPoint, radius] at hy
      change 4 ≤ (cornerCurve m 6 t 1 - -2) ^ 2 + (cornerCurve m 6 t 2 - 0) ^ 2
      nlinarith [hy.1, sq_nonneg (cornerCurve m 6 t 2)]
    · right; left
      norm_num [cornerPoint, radius] at hy
      change 4 ≤ (cornerCurve m 7 t 1 - -2) ^ 2 + (cornerCurve m 7 t 2 - 0) ^ 2
      nlinarith [hy.1, sq_nonneg (cornerCurve m 7 t 2)]

/-- Every actual closed connector is fixed at the endpoint of the L unwind. -/
theorem lMotion_final_baseline_off_l (m : ℕ) (t : ℝ) (ht : t ∈ Ico 0 (period m))
    (h1 : t ∉ Icc (boxStart m 1) (boxStart m 1 + width m))
    (h3 : t ∉ Icc (boxStart m 3) (boxStart m 3 + width m)) :
    (lMotion m).final (baseline m t) = baseline m t := by
  rcases baseline_off_l_geometry m t ht h1 h3 with h | h | ⟨hx, hx', hr⟩
  · exact lMotion_fixed_right m 1 _ h
  · exact lMotion_fixed_outer m 1 _ h
  · exact lMotion_final_fixed_cup m _ hx hx' hr

/-- The actual L motion on every source clock gives the independent literal polygon. -/
theorem lMotion_final_clock (m : ℕ) (t : ℝ) (ht : t ∈ Ico 0 (period m)) :
    (lMotion m).final (straightCurve m (Circle.exp (2 * Real.pi / period m * t))) = baseline m t := by
  rw [straightCurve_scaled_exp m t ht]
  have hm := Nat.cast_nonneg (α := ℝ) m
  by_cases h1 : t ∈ Icc (boxStart m 1) (boxStart m 1 + width m)
  · rw [straightRaw_l_box_source m 1 t (Or.inl rfl) h1, baseline_box_source m 1 t h1]
    change (lMotion m).final (lCenter m + strand (fullPhase m) 0 (boxParameter m 1 t)) =
      lCenter m + straight 0 (boxParameter m 1 t)
    apply lMotion_final_strand
    norm_num [boxStart] at h1
    norm_num [boxParameter, boxOrientation, boxStart, boxPhaseStart]
    dsimp [width] at h1 ⊢
    linarith [h1.2]
  · by_cases h3 : t ∈ Icc (boxStart m 3) (boxStart m 3 + width m)
    · rw [straightRaw_l_box_source m 3 t (Or.inr rfl) h3, baseline_box_source m 3 t h3]
      change (lMotion m).final (lCenter m + strand (fullPhase m) 1 (boxParameter m 3 t)) =
        lCenter m + straight 1 (boxParameter m 3 t)
      apply lMotion_final_strand
      norm_num [boxStart] at h3
      norm_num [boxParameter, boxOrientation, boxStart, boxPhaseStart]
      dsimp [width] at h3 ⊢
      linarith [h3.1]
    · rw [straightRaw_off_l m t h1 h3]
      exact lMotion_final_baseline_off_l m t ht h1 h3

/-- Actual global endpoint equality, including both strands, cup and outer return. -/
theorem lMotion_final_straightCurve (m : ℕ) (z : Circle) :
    (lMotion m).final (straightCurve m z) = baselineCurve m z := by
  obtain ⟨t, ht, hz⟩ := scaled_exp_surjective_Ico m z
  rw [← hz, baselineCurve_scaled_exp m t ht]
  exact lMotion_final_clock m t ht

/-- The endpoint is an actual globally smooth embedding derived from the motion. -/
def baselineSpaceEmbedding (m : ℕ) : TauCeti.SmoothCircleEmbedding 𝓘(ℝ, Space) Space :=
  (straightSpaceEmbedding m).transDiffeomorph (lMotion m).final

@[simp] theorem baselineSpaceEmbedding_apply (m : ℕ) (z : Circle) :
    baselineSpaceEmbedding m z = baselineCurve m z := by
  change (lMotion m).final (straightSpaceEmbedding m z) = _
  rw [straightSpaceEmbedding_apply, lMotion_final_straightCurve]

theorem baselineCurve_isSmoothEmbedding (m : ℕ) :
    Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, Space) ∞ (baselineCurve m) := by
  have he : (baselineSpaceEmbedding m : Circle → Space) = baselineCurve m :=
    funext (baselineSpaceEmbedding_apply m)
  rw [← he]
  exact ⟨(baselineSpaceEmbedding m).isImmersion, (baselineSpaceEmbedding m).isEmbedding⟩

/-- The independently defined endpoint lies in the actual coordinate plane. -/
theorem baselineCurve_height_zero (m : ℕ) (z : Circle) : baselineCurve m z 2 = 0 := by
  obtain ⟨t, ht, hz⟩ := scaled_exp_surjective_Ico m z
  rw [← hz, baselineCurve_scaled_exp m t ht]
  rcases source_interval_cover m t ht with ⟨r, hr⟩ | ⟨i, hi⟩
  · rw [DoubleTwistPieceEvaluations.baseline_eq_runAffine m r t hr]
    fin_cases r <;> norm_num [runAffine]
  · have he : baseline m t = cornerCurve m i t := DoubleTwistPieceEvaluations.baseline_eq_corner m i t hi
    rw [he, cornerCurve_height_zero]

local instance : Fact (Module.finrank ℝ SphereChart.E4 = 3 + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

/-- The compact actual L motion in the same fixed sphere chart. -/
def sphereLMotion (m : ℕ) : TauCeti.Diffeotopy (𝓡 3) ∞ KnotType.S3 :=
  chartDiffeotopy SphereChart.northPole (lMotion m) (lSupport m)
    (lSupport_isCompact m) (lMotion_fixed_off_support m)

theorem sphereLMotion_final_embedding (m : ℕ) (p : Space) :
    (sphereLMotion m).final (SphereChart.embedding p) =
      SphereChart.embedding ((lMotion m).final p) := by
  change (sphereLMotion m).final (SphereChart.embeddingAt SphereChart.northPole p) =
    SphereChart.embeddingAt SphereChart.northPole ((lMotion m).final p)
  rw [TauCeti.Diffeotopy.final_apply, sphereLMotion, chartDiffeotopy_apply_embedding]
  rfl

/-- An actual representative of the independent rounded polygon endpoint. -/
def baselineRepresentative (m : ℕ) : KnotType.Representative :=
  TauCeti.SmoothEmbedding.ofIsSmoothEmbedding (SphereChart.embedding ∘ baselineCurve m)
    ⟨EndpointEmbedding.embedding_comp_isImmersion (baselineCurve_isSmoothEmbedding m).1,
      SphereChart.embedding.isEmbedding.comp (baselineCurve_isSmoothEmbedding m).2⟩

@[simp] theorem baselineRepresentative_apply (m : ℕ) (z : Circle) :
    baselineRepresentative m z = SphereChart.embedding (baselineCurve m z) := rfl

theorem baselineRepresentative_scaled_exp (m : ℕ) (t : ℝ) (ht : t ∈ Ico 0 (period m)) :
    baselineRepresentative m (Circle.exp (2 * Real.pi / period m * t)) =
      SphereChart.embedding (baseline m t) := by
  rw [baselineRepresentative_apply, baselineCurve_scaled_exp m t ht]

/-- Entire closed representatives are related by the actual ambient endpoint action. -/
theorem sphereLMotion_final_representative (m : ℕ) (z : Circle) :
    (sphereLMotion m).final (straightRepresentative m z) = baselineRepresentative m z := by
  rw [straightRepresentative_apply, sphereLMotion_final_embedding,
    lMotion_final_straightCurve, baselineRepresentative_apply]

theorem straight_ambientEquiv_baseline (m : ℕ) :
    KnotType.AmbientEquiv (straightRepresentative m) (baselineRepresentative m) :=
  KnotType.AmbientEquiv.of_diffeotopy (sphereLMotion m) (sphereLMotion_final_representative m)

def baselineKnot (m : ℕ) : KnotType.Knot := KnotType.mk (baselineRepresentative m)

theorem straightKnot_eq_baselineKnot (m : ℕ) : straightKnot m = baselineKnot m :=
  (KnotType.mk_eq_mk_iff _ _).mpr (straight_ambientEquiv_baseline m)

theorem cancelledKnot_eq_baselineKnot (m : ℕ) :
    DoubleTwistCancelledHeight.cancelledKnot m = baselineKnot m :=
  (cancelledKnot_eq_straightKnot m).trans (straightKnot_eq_baselineKnot m)

/-- The actual m crossing changes followed by both actual closed ambient rotations. -/
theorem geometric_path_to_baseline (m : ℕ) : ExactPath Crossing m (actualKnot m) (baselineKnot m) := by
  rw [← straightKnot_eq_baselineKnot]
  exact geometric_path_to_straight m

theorem crossingDistance_to_baseline_le (m : ℕ) :
    crossingDistance (actualKnot m) (baselineKnot m) ≤ (m : ℕ∞) :=
  crossingDistance_le_of_exactPath (geometric_path_to_baseline m)

/-- The remaining polygon-to-round identification is retained as an endpoint cost. -/
theorem unknottingCost_le_baseline_endpoint (m : ℕ) :
    unknottingCost (actualKnot m) ≤ (m : ℕ∞) + unknottingCost (baselineKnot m) := by
  rw [← straightKnot_eq_baselineKnot]
  exact unknottingCost_le_straight_endpoint m

end KnotHolonomy.Family.DoubleTwistLCapUnwind





