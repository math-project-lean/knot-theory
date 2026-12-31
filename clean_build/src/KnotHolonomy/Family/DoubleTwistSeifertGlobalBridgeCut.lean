import KnotHolonomy.Family.DoubleTwistSeifertCircles
import KnotHolonomy.Family.DoubleTwistBaselineCut

/-!
# The literal height-three cuts of the global actual Seifert circle

The twist and smoothing corrections are evaluated on their actual source
pieces.  The two cuts are then transported through the actual arclength
clocks of the eight-piece none circle.  No planar filling or surface claim
is part of this module.
-/

noncomputable section
open Set Function Filter Topology
open scoped Manifold ContDiff BigOperators
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

namespace KnotHolonomy.Family.DoubleTwistSeifertGlobalBridgeCut
open SmoothTwistBox DoubleTwistLayout DoubleTwistCurve DoubleTwistEmbedding
open DoubleTwistPieceData DoubleTwistIntervals DoubleTwistPieceSeparation
open DoubleTwistPieceEvaluations
open KnotHolonomy.Unknotting.DiagramEquivalence
open DoubleTwistProjection DoubleTwistBaselineCut DoubleTwistSeifertPermutation
open DoubleTwistSeifertSourcePieces DoubleTwistSeifertCircles
open KnotHolonomy.Geometry OrientedCrossingSmoothing OrientedSmoothingClockOrder

/-- Every actual twist-bearing run stays strictly below the cutting line.
This uses the true cosine corrections, including both corrections on run two. -/
theorem twist_run_height_lt_three (m : ℕ) (t : ℝ) (r : Fin 9)
    (hr : r = 0 ∨ r = 2 ∨ r = 4) : runPoint m r t 1 < 3 := by
  have h0 := Real.cos_le_one (fullPhase m (t - 1))
  have h1 := Real.cos_le_one (fullPhase m (3 * width m + 9 - t))
  have h2 := Real.neg_one_le_cos (fullPhase m (4 * width m + 13 - t))
  have h3 := Real.neg_one_le_cos (fullPhase m (t - 5 * width m - 25))
  rcases hr with rfl | rfl | rfl
  all_goals norm_num [runPoint, runAffine, runCorrection, correction, strand, straight,
    strandSign]
  all_goals linarith

/-- Exact comparison at height three, proved by all nine actual runs and all
 eight actual rounded corner maps.  The comparison does not assert that the
 twisted planar curve equals the baseline. -/
theorem raw_height_three_comparison (m : ℕ) (t : ℝ) (ht : t ∈ Ico 0 (period m)) :
    (rawProjected m t 1 = 3 ↔ baseline m t 1 = 3) ∧
    (3 < rawProjected m t 1 ↔ 3 < baseline m t 1) := by
  rcases source_interval_cover m t ht with ⟨r, hr⟩ | ⟨i, hi⟩
  · rw [rawProjected, Function.comp_apply, projection_one,
      rawCurve_eq_runPoint m r t hr,
      DoubleTwistPieceEvaluations.baseline_eq_runAffine m r t hr]
    by_cases htw : r = 0 ∨ r = 2 ∨ r = 4
    · have h := twist_run_height_lt_three m t r htw
      have hb : runAffine m r t 1 < 3 := by
        rcases htw with rfl | rfl | rfl <;> norm_num [runAffine]
      constructor <;> constructor <;> intro hc <;> linarith
    · fin_cases r <;> simp_all [runPoint, runCorrection]
  · rw [rawProjected, Function.comp_apply, projection_one,
      rawCurve_eq_cornerCurve m i t hi,
      DoubleTwistPieceEvaluations.baseline_eq_corner m i t hi]
    exact ⟨Iff.rfl, Iff.rfl⟩

/-- The actual closed projected curve has precisely two height-three clocks. -/
theorem raw_height_eq_three_iff (m : ℕ) (t : ℝ) (ht : t ∈ Ico 0 (period m)) :
    rawProjected m t 1 = 3 ↔ t = rightCutClock m ∨ t = leftCutClock m :=
  (raw_height_three_comparison m t ht).1.trans (baseline_height_eq_three_iff m t ht)

/-- The actual upper return arc is exactly the open interval between the cuts. -/
theorem raw_height_gt_three_iff (m : ℕ) (t : ℝ) (ht : t ∈ Ico 0 (period m)) :
    3 < rawProjected m t 1 ↔ rightCutClock m < t ∧ t < leftCutClock m :=
  (raw_height_three_comparison m t ht).2.trans (baseline_height_gt_three_iff m t ht)

theorem raw_height_lt_three_iff (m : ℕ) (t : ℝ) (ht : t ∈ Ico 0 (period m)) :
    rawProjected m t 1 < 3 ↔ t < rightCutClock m ∨ leftCutClock m < t := by
  have he := raw_height_eq_three_iff m t ht
  have hg := raw_height_gt_three_iff m t ht
  have hRL := rightCutClock_lt_leftCutClock m
  constructor
  · intro h
    by_contra hn
    push Not at hn
    by_cases hR : t = rightCutClock m
    · linarith [he.mpr (Or.inl hR)]
    · by_cases hL : t = leftCutClock m
      · linarith [he.mpr (Or.inr hL)]
      · have hy := hg.mpr ⟨lt_of_le_of_ne hn.1 (Ne.symm hR), lt_of_le_of_ne hn.2 hL⟩
        linarith
  · intro h
    rcases lt_trichotomy (rawProjected m t 1) 3 with hl | heq | hh
    · exact hl
    · rcases he.mp heq with hc | hc <;> rcases h with h | h <;> linarith
    · have hc := hg.mp hh
      rcases h with h | h <;> linarith [hc.1, hc.2]

/-- Literal actual affine right cut collar. -/
theorem raw_right_cut_collar (m : ℕ) (t : ℝ)
    (ht : t ∈ Icc (rightCutClock m - 1 / 2) (rightCutClock m + 1 / 2)) :
    rawProjected m t = ![2 * width m + 7, 3 + (t - rightCutClock m)] := by
  rw [rawProjected, Function.comp_apply, rawCurve_eq_runPoint m 5 t
    (right_cut_collar_mem_run m t ht)]
  ext j
  fin_cases j <;> norm_num [PlanarLift.projection, runPoint, runAffine, runCorrection, rightCutClock]
  ring

theorem raw_left_cut_collar (m : ℕ) (t : ℝ)
    (ht : t ∈ Icc (leftCutClock m - 1 / 2) (leftCutClock m + 1 / 2)) :
    rawProjected m t = ![-3, 3 - (t - leftCutClock m)] := by
  rw [rawProjected, Function.comp_apply, rawCurve_eq_runPoint m 7 t
    (left_cut_collar_mem_run m t ht)]
  ext j
  fin_cases j <;> norm_num [PlanarLift.projection, runPoint, runAffine, runCorrection, leftCutClock]
  ring


@[simp] theorem globalCycleDart_eq_globalDart (m : ℕ) (hm : 0 < m) (a : Fin 4) :
    globalCycleDart m hm a = globalDart m hm a := rfl

/-- Actual positive source successor, before the Seifert branch swap. -/
theorem global_sourceSuccessor (m : ℕ) (hm : 0 < m) (a : Fin 4) :
    sourceSuccessor m (globalCycleDart m hm a) =
      crossingSwap m (globalCycleDart m hm (finRotate 4 a)) := by
  have h := congrArg (crossingSwap m) (globalCycleDart_step m hm a)
  change crossingSwap m (crossingSwap m (sourceSuccessor m (globalCycleDart m hm a))) = _ at h
  simpa only [crossingSwap_involutive] using h

private theorem rotate_four (a : Fin 4) :
    finRotate 4 a = (![1, 2, 3, 0] : Fin 4 → Fin 4) a := by
  fin_cases a
  · exact finRotate_of_lt (n := 3) (k := 0) (by omega)
  · exact finRotate_of_lt (n := 3) (k := 1) (by omega)
  · exact finRotate_of_lt (n := 3) (k := 2) (by omega)
  · exact finRotate_last'

/-- Literal root clocks of the four global-cycle old pieces. -/
theorem global_dartClock (m : ℕ) (hm : 0 < m) (a : Fin 4) :
    dartClock m (globalCycleDart m hm a) =
      (![width m - 3 / 2, 6 * width m + 45 / 2,
        4 * width m + 25 / 2, 3 * width m + 17 / 2] : Fin 4 → ℝ) a := by
  have hc : ((2 * m - 1 : ℕ) : ℝ) = 2 * (m : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  fin_cases a <;> norm_num [globalCycleDart_eq_globalDart, globalDart, zeroHalf, lastHalf,
    dartClock, DoubleTwistCrossingIndex.sourceClock, DoubleTwistCrossingIndex.traversalClock,
    DoubleTwistCrossingIndex.physicalBoxTraversal, DoubleTwistCrossingIndex.rootParameter,
    hc, width] <;> ring

/-- The four next old source roots, before reconnecting their paired strands. -/
theorem global_next_dartClock (m : ℕ) (hm : 0 < m) (a : Fin 4) :
    dartClock m (sourceSuccessor m (globalCycleDart m hm a)) =
      (![2 * width m + 23 / 2, 3 / 2,
        5 * width m + 51 / 2, 3 * width m + 31 / 2] : Fin 4 → ℝ) a := by
  rw [global_sourceSuccessor, rotate_four]
  have hc : ((2 * m - 1 : ℕ) : ℝ) = 2 * (m : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  fin_cases a <;> norm_num [globalCycleDart_eq_globalDart, globalDart, zeroHalf, lastHalf,
    crossingSwap_apply, dartClock, DoubleTwistCrossingIndex.sourceClock,
    DoubleTwistCrossingIndex.traversalClock, DoubleTwistCrossingIndex.physicalBoxTraversal,
    DoubleTwistCrossingIndex.rootParameter, Fin.rev, hc, width] <;> ring

theorem global_wrapOffset (m : ℕ) (hm : 0 < m) (a : Fin 4) :
    wrapOffset m (globalCycleDart m hm a) = if a = 1 then period m else 0 := by
  have hA := width_ge_two m
  unfold wrapOffset
  rw [global_dartClock, global_next_dartClock]
  fin_cases a <;> norm_num <;> intro h <;> linarith

/-- Exact source windows, using proved portal bounds rather than prescribed portal sizes. -/
theorem global_old_interval_bounds (m : ℕ) (hm : 0 < m) (a : Fin 4) (v : ℝ)
    (hv : v ∈ Icc (oldClockStart m (globalCycleDart m hm a))
      (oldClockEnd m (globalCycleDart m hm a))) :
    (![width m - 3 / 2, 6 * width m + 45 / 2,
        4 * width m + 25 / 2, 3 * width m + 17 / 2] : Fin 4 → ℝ) a < v ∧
    v < (![2 * width m + 23 / 2, period m + 3 / 2,
        5 * width m + 51 / 2, 3 * width m + 31 / 2] : Fin 4 → ℝ) a := by
  have hs := oldClockStart_bounds m (globalCycleDart m hm a)
  have he := oldClockEnd_bounds m (globalCycleDart m hm a)
  rw [global_dartClock] at hs
  simp only [nextRootClock, global_next_dartClock, global_wrapOffset] at he
  fin_cases a <;> norm_num at hs he hv ⊢ <;> constructor <;> linarith [hv.1, hv.2, hs.1, he.2]

/-- Both literal outer cuts lie strictly inside the single global old source window. -/
theorem outer_cuts_mem_old_interval (m : ℕ) (hm : 0 < m) :
    oldClockStart m (globalCycleDart m hm 1) < rightCutClock m ∧
    leftCutClock m < oldClockEnd m (globalCycleDart m hm 1) := by
  have hA := width_ge_two m
  have hs := oldClockStart_bounds m (globalCycleDart m hm 1)
  have he := oldClockEnd_bounds m (globalCycleDart m hm 1)
  rw [global_dartClock] at hs
  simp only [nextRootClock, global_next_dartClock, global_wrapOffset] at he
  norm_num [rightCutClock, leftCutClock, period] at hs he ⊢
  constructor <;> linarith [hs.2, he.1]

/-- Actual old-source reduction, including the literal wrap. -/
theorem clockCurve_eq_raw_reduced (m : ℕ) (d : CrossingDart m) (v : ℝ)
    (hv : v ∈ Icc (oldClockStart m d) (oldClockEnd m d)) :
    clockCurve m v = rawProjected m (reducedClock m v) := by
  have hr := reducedClock_mem_Ico m d v hv
  change projectedCurve m (Circle.exp (2 * Real.pi / period m * v)) = _
  rw [← clockExp_reducedClock m v]
  change clockCurve m (reducedClock m v) = _
  rw [clockCurve_eq_periodize]
  exact PeriodicCircleCurve.periodize_eq_on_Ico (period_pos m) (rawProjected m) hr

/-- The other three old pieces lie before the first cutting clock. -/
theorem global_other_old_clock_lt_right (m : ℕ) (hm : 0 < m) (a : Fin 4)
    (ha : a ≠ 1) (v : ℝ)
    (hv : v ∈ Icc (oldClockStart m (globalCycleDart m hm a))
      (oldClockEnd m (globalCycleDart m hm a))) : v < rightCutClock m := by
  have hb := global_old_interval_bounds m hm a v hv
  have hA := width_ge_two m
  fin_cases a
  · norm_num [rightCutClock] at hb ⊢
    linarith [hb.2]
  · exact False.elim (ha rfl)
  · norm_num [rightCutClock] at hb ⊢
    linarith [hb.2]
  · norm_num [rightCutClock] at hb ⊢
    linarith [hb.2]

/-- Classification on the literal old pieces of the none cycle. -/
theorem global_old_height_eq_three_iff (m : ℕ) (hm : 0 < m) (a : Fin 4) (t : ℝ)
    (ht : t ∈ Icc 0 1) :
    oldArc m (globalCycleDart m hm a) t 1 = 3 ↔
      a = 1 ∧ (oldClock m (globalCycleDart m hm a) t = rightCutClock m ∨
        oldClock m (globalCycleDart m hm a) t = leftCutClock m) := by
  let v := oldClock m (globalCycleDart m hm a) t
  have hv := oldClock_mem_interval m (globalCycleDart m hm a) t ht
  have hr := reducedClock_mem_Ico m (globalCycleDart m hm a) v hv
  have hRL := rightCutClock_lt_leftCutClock m
  have hLP := leftCutClock_lt_period m
  change clockCurve m v 1 = 3 ↔ a = 1 ∧ (v = rightCutClock m ∨ v = leftCutClock m)
  rw [clockCurve_eq_raw_reduced m _ v hv, raw_height_eq_three_iff m _ hr]
  by_cases ha : a = 1
  · subst a
    simp only [true_and]
    by_cases hp : v < period m
    · simp only [reducedClock, hp, ite_true]
    · have hb := (global_old_interval_bounds m hm 1 v hv).2
      norm_num only [Matrix.cons_val_one, Matrix.cons_val_zero] at hb
      have hvp := le_of_not_gt hp
      have hnR : v ≠ rightCutClock m := by intro h; linarith
      have hnL : v ≠ leftCutClock m := by intro h; linarith
      have hsR : v - period m ≠ rightCutClock m := by
        intro h
        dsimp [rightCutClock] at h
        linarith [width_ge_two m]
      have hsL : v - period m ≠ leftCutClock m := by
        intro h
        dsimp [leftCutClock] at h
        linarith [width_ge_two m]
      simp only [reducedClock, hp, ite_false, hnR, hnL, hsR, hsL, or_self]
  · have hb := global_other_old_clock_lt_right m hm a ha v hv
    have hp : v < period m := hb.trans (hRL.trans hLP)
    have hnR : v ≠ rightCutClock m := ne_of_lt hb
    have hnL : v ≠ leftCutClock m := ne_of_lt (hb.trans hRL)
    simp only [reducedClock, hp, ite_true, ha, false_and, hnR, hnL, or_self]

theorem global_old_height_gt_three_iff (m : ℕ) (hm : 0 < m) (a : Fin 4) (t : ℝ)
    (ht : t ∈ Icc 0 1) :
    3 < oldArc m (globalCycleDart m hm a) t 1 ↔
      a = 1 ∧ rightCutClock m < oldClock m (globalCycleDart m hm a) t ∧
        oldClock m (globalCycleDart m hm a) t < leftCutClock m := by
  let v := oldClock m (globalCycleDart m hm a) t
  have hv := oldClock_mem_interval m (globalCycleDart m hm a) t ht
  have hr := reducedClock_mem_Ico m (globalCycleDart m hm a) v hv
  have hRL := rightCutClock_lt_leftCutClock m
  have hLP := leftCutClock_lt_period m
  change 3 < clockCurve m v 1 ↔ a = 1 ∧ rightCutClock m < v ∧ v < leftCutClock m
  rw [clockCurve_eq_raw_reduced m _ v hv, raw_height_gt_three_iff m _ hr]
  by_cases ha : a = 1
  · subst a
    simp only [true_and]
    by_cases hp : v < period m
    · simp only [reducedClock, hp, ite_true]
    · have hb := (global_old_interval_bounds m hm 1 v hv).2
      norm_num only [Matrix.cons_val_one, Matrix.cons_val_zero] at hb
      have hvp := le_of_not_gt hp
      have hnL : ¬v < leftCutClock m := by intro h; linarith
      have hsR : ¬rightCutClock m < v - period m := by
        intro h
        dsimp [rightCutClock] at h
        linarith [width_ge_two m]
      simp only [reducedClock, hp, ite_false, hnL, hsR, and_false, false_and]
  · have hb := global_other_old_clock_lt_right m hm a ha v hv
    have hp : v < period m := hb.trans (hRL.trans hLP)
    have hnR : ¬rightCutClock m < v := by linarith
    simp only [reducedClock, hp, ite_true, ha, false_and, hnR]

/-- Every actual smoothing cap stays below height three on its entire closed source. -/
theorem capArc_height_lt_three (m : ℕ) (d : CrossingDart m) (t : ℝ)
    (ht : t ∈ Icc (-portalTime m d.1) (portalTime m d.1)) : capArc m d t 1 < 3 := by
  have ht' : |t| ≤ portalTime m d.1 := abs_le.mpr ht
  have hy : |capSourceDirection m d.1 * t| ≤ 3 * targetRadius m d.1.2 / 2 := by
    calc
      _ = |capSourceDirection m d.1| * |t| := abs_mul _ _
      _ ≤ |capSourceDirection m d.1| * portalTime m d.1 :=
        mul_le_mul_of_nonneg_left ht' (abs_nonneg _)
      _ = |capSourceDirection m d.1 * portalTime m d.1| := by
        rw [abs_mul, abs_of_pos (portalTime_pos m d.1)]
      _ = _ := portalTime_scaled_abs m d.1
  have hR := targetRadius_le m d.1.2
  have hσ := (abs_le.mp hy).2
  change DoubleTwistCrossingIndex.physicalTranslation m d.1.1 1 + capSourceDirection m d.1 * t < 3
  have hp : DoubleTwistCrossingIndex.physicalTranslation m d.1.1 1 ≤ 0 := by
    rcases d with ⟨⟨p, k⟩, j⟩
    fin_cases p <;> norm_num [DoubleTwistCrossingIndex.physicalTranslation]
  linarith


/-- The literal none-circle data, without a replacement parametrization. -/
abbrev data (m : ℕ) (hm : 0 < m) := globalCircleData m hm

def cutPiece : Fin 8 := finProdFinEquiv ((1 : Fin 4), (0 : Fin 2))
def outerDart (m : ℕ) (hm : 0 < m) : CrossingDart m := globalCycleDart m hm 1

def outerParameter (m : ℕ) (hm : 0 < m) (v : ℝ) : ℝ :=
  (v - oldClockStart m (outerDart m hm)) /
    (oldClockEnd m (outerDart m hm) - oldClockStart m (outerDart m hm))

def outerArcClock (m : ℕ) (hm : 0 < m) (v : ℝ) : ℝ :=
  oldArcClock m (outerDart m hm) (outerParameter m hm v)

def outerClock (m : ℕ) (hm : 0 < m) (v : ℝ) : ℝ :=
  (data m hm).clock cutPiece.val + outerArcClock m hm v

/-- The actual arclength clocks of the two height-three cuts. -/
def rightClock (m : ℕ) (hm : 0 < m) : ℝ := outerClock m hm (rightCutClock m)
def leftClock (m : ℕ) (hm : 0 < m) : ℝ := outerClock m hm (leftCutClock m)

/-- Literal zero-height lift of the frozen actual none circle. -/
def spatialCurve (m : ℕ) (hm : 0 < m) : Circle → Space :=
  PlanarLift.lift (actualSeifertCircle m hm none) (fun _ => 0)

@[simp] theorem data_cut_arc (m : ℕ) (hm : 0 < m) :
    (data m hm).arc cutPiece = normalizedOldArc m (outerDart m hm) :=
  alternatingArc_old m 4 (globalCycleDart m hm) 1

@[simp] theorem data_cut_length (m : ℕ) (hm : 0 < m) :
    (data m hm).length cutPiece = oldArcLength m (outerDart m hm) :=
  alternatingLength_old m 4 (globalCycleDart m hm) 1

@[simp] theorem oldClock_outerParameter (m : ℕ) (hm : 0 < m) (v : ℝ) :
    oldClock m (outerDart m hm) (outerParameter m hm v) = v := by
  have hΔ := (sub_pos.mpr (oldClock_start_lt_end m (outerDart m hm))).ne'
  dsimp [oldClock, outerParameter]
  field_simp [hΔ]
  ring

theorem outerParameter_strictMono (m : ℕ) (hm : 0 < m) :
    StrictMono (outerParameter m hm) := by
  intro v w hvw
  exact (div_lt_div_iff_of_pos_right
    (sub_pos.mpr (oldClock_start_lt_end m (outerDart m hm)))).mpr (sub_lt_sub_right hvw _)

theorem outerArcClock_strictMono (m : ℕ) (hm : 0 < m) :
    StrictMono (outerArcClock m hm) :=
  (oldArcClock_strictMono m (outerDart m hm)).comp (outerParameter_strictMono m hm)

theorem outerClock_strictMono (m : ℕ) (hm : 0 < m) : StrictMono (outerClock m hm) := by
  intro v w hvw
  simpa only [outerClock, add_comm] using add_lt_add_left (outerArcClock_strictMono m hm hvw) ((data m hm).clock cutPiece.val)

theorem outerParameter_mem_Icc (m : ℕ) (hm : 0 < m) (v : ℝ)
    (hv : v ∈ Icc (oldClockStart m (outerDart m hm)) (oldClockEnd m (outerDart m hm))) :
    outerParameter m hm v ∈ Icc 0 1 := by
  have hΔ := sub_pos.mpr (oldClock_start_lt_end m (outerDart m hm))
  constructor
  · exact div_nonneg (sub_nonneg.mpr hv.1) hΔ.le
  · apply (div_le_iff₀ hΔ).mpr
    linarith [hv.2]

theorem outerParameter_mem_Ioo (m : ℕ) (hm : 0 < m) (v : ℝ)
    (hv : v ∈ Ioo (oldClockStart m (outerDart m hm)) (oldClockEnd m (outerDart m hm))) :
    outerParameter m hm v ∈ Ioo 0 1 := by
  have hΔ := sub_pos.mpr (oldClock_start_lt_end m (outerDart m hm))
  constructor
  · exact div_pos (sub_pos.mpr hv.1) hΔ
  · apply (div_lt_iff₀ hΔ).mpr
    linarith [hv.2]

theorem outerArcClock_mem_Icc (m : ℕ) (hm : 0 < m) (v : ℝ)
    (hv : v ∈ Icc (oldClockStart m (outerDart m hm)) (oldClockEnd m (outerDart m hm))) :
    outerArcClock m hm v ∈ Icc 0 (oldArcLength m (outerDart m hm)) := by
  have ht := outerParameter_mem_Icc m hm v hv
  have hC := oldArcClock_strictMono m (outerDart m hm)
  constructor
  · simpa only [outerArcClock, oldArcClock_base] using hC.monotone ht.1
  · exact hC.monotone ht.2

theorem outerArcClock_mem_Ioo (m : ℕ) (hm : 0 < m) (v : ℝ)
    (hv : v ∈ Ioo (oldClockStart m (outerDart m hm)) (oldClockEnd m (outerDart m hm))) :
    outerArcClock m hm v ∈ Ioo 0 (oldArcLength m (outerDart m hm)) := by
  have ht := outerParameter_mem_Ioo m hm v hv
  have hC := oldArcClock_strictMono m (outerDart m hm)
  constructor
  · simpa only [outerArcClock, oldArcClock_base] using hC ht.1
  · exact hC ht.2

theorem rightCutClock_mem_outer (m : ℕ) (hm : 0 < m) :
    rightCutClock m ∈ Ioo (oldClockStart m (outerDart m hm)) (oldClockEnd m (outerDart m hm)) :=
  ⟨(outer_cuts_mem_old_interval m hm).1,
    (rightCutClock_lt_leftCutClock m).trans (outer_cuts_mem_old_interval m hm).2⟩

theorem leftCutClock_mem_outer (m : ℕ) (hm : 0 < m) :
    leftCutClock m ∈ Ioo (oldClockStart m (outerDart m hm)) (oldClockEnd m (outerDart m hm)) :=
  ⟨(outer_cuts_mem_old_interval m hm).1.trans (rightCutClock_lt_leftCutClock m),
    (outer_cuts_mem_old_interval m hm).2⟩

/-- Both actual arclength cuts lie in the interior of the same literal old piece. -/
theorem cut_clocks_mem_piece (m : ℕ) (hm : 0 < m) :
    (data m hm).clock cutPiece.val < rightClock m hm ∧
    leftClock m hm < (data m hm).clock (cutPiece.val + 1) := by
  have hR := outerArcClock_mem_Ioo m hm _ (rightCutClock_mem_outer m hm)
  have hL := outerArcClock_mem_Ioo m hm _ (leftCutClock_mem_outer m hm)
  rw [(data m hm).clock_succ, (data m hm).lengthAt_eq cutPiece.val cutPiece.isLt,
    data_cut_length]
  constructor <;> dsimp [rightClock, leftClock, outerClock] <;> linarith [hR.1, hL.2]

theorem rightClock_pos (m : ℕ) (hm : 0 < m) : 0 < rightClock m hm := by
  have hc : 0 ≤ (data m hm).clock cutPiece.val := by
    simpa only [FiniteRegularArcCircle.Data.clock_zero] using (data m hm).clock_mono (Nat.zero_le cutPiece.val)
  exact lt_of_le_of_lt hc (cut_clocks_mem_piece m hm).1

theorem rightClock_lt_leftClock (m : ℕ) (hm : 0 < m) : rightClock m hm < leftClock m hm :=
  outerClock_strictMono m hm (rightCutClock_lt_leftCutClock m)

theorem leftClock_lt_period (m : ℕ) (hm : 0 < m) : leftClock m hm < (data m hm).period :=
  (cut_clocks_mem_piece m hm).2.trans_le ((data m hm).clock_mono (by decide : cutPiece.val + 1 ≤ 8))

theorem rightClock_mem_Ico (m : ℕ) (hm : 0 < m) : rightClock m hm ∈ Ico 0 (data m hm).period :=
  ⟨(rightClock_pos m hm).le, (rightClock_lt_leftClock m hm).trans (leftClock_lt_period m hm)⟩

theorem leftClock_mem_Ico (m : ℕ) (hm : 0 < m) : leftClock m hm ∈ Ico 0 (data m hm).period :=
  ⟨((rightClock_pos m hm).trans (rightClock_lt_leftClock m hm)).le, leftClock_lt_period m hm⟩

/-- The actual plane circle evaluated on a closed old/cap piece. -/
theorem circle_piece (m : ℕ) (hm : 0 < m) (i : Fin 8) (s : ℝ)
    (hs : s ∈ Icc 0 ((data m hm).length i)) :
    actualSeifertCircle m hm none
      (Circle.exp (2 * Real.pi / (data m hm).period * ((data m hm).clock i.val + s))) =
        planeCoordinatesDiffeomorph ((data m hm).arc i s) :=
  congrArg planeCoordinatesDiffeomorph ((data m hm).circleCurve_scaled_exp_arc i s hs)

/-- Literal whole outer old-arc source identity after genuine arclength change. -/
theorem circle_outerClock (m : ℕ) (hm : 0 < m) (v : ℝ)
    (hv : v ∈ Icc (oldClockStart m (outerDart m hm)) (oldClockEnd m (outerDart m hm))) :
    actualSeifertCircle m hm none (Circle.exp (2 * Real.pi / (data m hm).period * outerClock m hm v)) =
      clockCurve m v := by
  have hs : outerArcClock m hm v ∈ Icc 0 ((data m hm).length cutPiece) := by
    rw [data_cut_length]
    exact outerArcClock_mem_Icc m hm v hv
  rw [outerClock, circle_piece m hm cutPiece _ hs, data_cut_arc]
  rw [outerArcClock, normalizedOldArc_clock]
  change oldArc m (outerDart m hm) (outerParameter m hm v) = _
  rw [oldArc, Function.comp_apply, oldClock_outerParameter]


@[simp] theorem outerParameter_oldClock (m : ℕ) (hm : 0 < m) (t : ℝ) :
    outerParameter m hm (oldClock m (outerDart m hm) t) = t := by
  apply (oldClock_strictMono m (outerDart m hm)).injective
  rw [oldClock_outerParameter]

/-- Exact source-order transport through the genuine selected arclength clock. -/
theorem outer_arc_clock_compare (m : ℕ) (hm : 0 < m) (v s : ℝ) :
    (outerArcClock m hm v = s ↔ v = oldClock m (outerDart m hm) ((oldArcClock m (outerDart m hm)).symm s)) ∧
    (outerArcClock m hm v < s ↔ v < oldClock m (outerDart m hm) ((oldArcClock m (outerDart m hm)).symm s)) ∧
    (s < outerArcClock m hm v ↔ oldClock m (outerDart m hm) ((oldArcClock m (outerDart m hm)).symm s) < v) := by
  let C := oldArcClock m (outerDart m hm)
  let hC := oldArcClock_strictMono m (outerDart m hm)
  let hO := oldClock_strictMono m (outerDart m hm)
  constructor
  · calc
      outerArcClock m hm v = s ↔ C (outerParameter m hm v) = C (C.symm s) := by rw [C.apply_symm_apply]; rfl
      _ ↔ outerParameter m hm v = C.symm s := C.injective.eq_iff
      _ ↔ oldClock m (outerDart m hm) (outerParameter m hm v) = oldClock m (outerDart m hm) (C.symm s) := hO.injective.eq_iff.symm
      _ ↔ _ := by rw [oldClock_outerParameter]
  · constructor
    · calc
        outerArcClock m hm v < s ↔ C (outerParameter m hm v) < C (C.symm s) := by rw [C.apply_symm_apply]; rfl
        _ ↔ outerParameter m hm v < C.symm s := hC.lt_iff_lt
        _ ↔ oldClock m (outerDart m hm) (outerParameter m hm v) < oldClock m (outerDart m hm) (C.symm s) := hO.lt_iff_lt.symm
        _ ↔ _ := by rw [oldClock_outerParameter]
    · calc
        s < outerArcClock m hm v ↔ C (C.symm s) < C (outerParameter m hm v) := by rw [C.apply_symm_apply]; rfl
        _ ↔ C.symm s < outerParameter m hm v := hC.lt_iff_lt
        _ ↔ oldClock m (outerDart m hm) (C.symm s) < oldClock m (outerDart m hm) (outerParameter m hm v) := hO.lt_iff_lt.symm
        _ ↔ _ := by rw [oldClock_outerParameter]

theorem normalized_old_height_eq_three_iff (m : ℕ) (hm : 0 < m) (a : Fin 4) (s : ℝ)
    (hs : s ∈ Icc 0 (oldArcLength m (globalCycleDart m hm a))) :
    planeCoordinatesDiffeomorph (normalizedOldArc m (globalCycleDart m hm a) s) 1 = 3 ↔
      a = 1 ∧ (s = outerArcClock m hm (rightCutClock m) ∨ s = outerArcClock m hm (leftCutClock m)) := by
  change oldArc m (globalCycleDart m hm a) ((oldArcClock m (globalCycleDart m hm a)).symm s) 1 = 3 ↔ _
  rw [global_old_height_eq_three_iff m hm a _ (oldArcClock_symm_mem m _ s hs)]
  by_cases ha : a = 1
  · subst a
    simp only [true_and]
    have hR := (outer_arc_clock_compare m hm (rightCutClock m) s).1
    have hL := (outer_arc_clock_compare m hm (leftCutClock m) s).1
    constructor
    · rintro (h | h)
      · exact Or.inl ((hR.mpr h.symm).symm)
      · exact Or.inr ((hL.mpr h.symm).symm)
    · rintro (h | h)
      · exact Or.inl (hR.mp h.symm).symm
      · exact Or.inr (hL.mp h.symm).symm
  · simp only [ha, false_and]

theorem normalized_old_height_gt_three_iff (m : ℕ) (hm : 0 < m) (a : Fin 4) (s : ℝ)
    (hs : s ∈ Icc 0 (oldArcLength m (globalCycleDart m hm a))) :
    3 < planeCoordinatesDiffeomorph (normalizedOldArc m (globalCycleDart m hm a) s) 1 ↔
      a = 1 ∧ outerArcClock m hm (rightCutClock m) < s ∧ s < outerArcClock m hm (leftCutClock m) := by
  change 3 < oldArc m (globalCycleDart m hm a) ((oldArcClock m (globalCycleDart m hm a)).symm s) 1 ↔ _
  rw [global_old_height_gt_three_iff m hm a _ (oldArcClock_symm_mem m _ s hs)]
  by_cases ha : a = 1
  · subst a
    simp only [true_and]
    exact and_congr (outer_arc_clock_compare m hm (rightCutClock m) s).2.1.symm
      (outer_arc_clock_compare m hm (leftCutClock m) s).2.2.symm
  · simp only [ha, false_and]

theorem normalized_cap_height_lt_three (m : ℕ) (d : CrossingDart m) (s : ℝ)
    (hs : s ∈ Icc 0 (capArcLength m d)) :
    planeCoordinatesDiffeomorph (normalizedCapArc m d s) 1 < 3 :=
  capArc_height_lt_three m d _ (capArcClock_symm_mem m d s hs)

/-- Any other finite source piece lies entirely outside the two interior cut clocks. -/
theorem other_piece_clock_outside (m : ℕ) (hm : 0 < m) (i : Fin 8) (hi : i ≠ cutPiece)
    (t : ℝ) (ht : t ∈ Ico ((data m hm).clock i.val) ((data m hm).clock (i.val + 1))) :
    t < rightClock m hm ∨ leftClock m hm < t := by
  have hv : i.val ≠ cutPiece.val := fun h => hi (Fin.ext h)
  by_cases hlo : i.val < cutPiece.val
  · left
    exact ht.2.trans_le ((data m hm).clock_mono (by omega)) |>.trans (cut_clocks_mem_piece m hm).1
  · right
    have hhi : cutPiece.val + 1 ≤ i.val := by omega
    exact (cut_clocks_mem_piece m hm).2.trans_le ((data m hm).clock_mono hhi) |>.trans_le ht.1

private theorem product_old_ne (a : Fin 4) (ha : a ≠ 1) :
    finProdFinEquiv (a, (0 : Fin 2)) ≠ cutPiece := by
  intro h
  exact ha (congrArg Prod.fst (finProdFinEquiv.injective h))

private theorem product_cap_ne (a : Fin 4) :
    finProdFinEquiv (a, (1 : Fin 2)) ≠ cutPiece := by
  intro h
  have hb := congrArg Prod.snd (finProdFinEquiv.injective h)
  norm_num at hb

@[simp] theorem data_old_arc (m : ℕ) (hm : 0 < m) (a : Fin 4) :
    (data m hm).arc (finProdFinEquiv (a, (0 : Fin 2))) = normalizedOldArc m (globalCycleDart m hm a) :=
  alternatingArc_old m 4 (globalCycleDart m hm) a

@[simp] theorem data_cap_arc (m : ℕ) (hm : 0 < m) (a : Fin 4) :
    (data m hm).arc (finProdFinEquiv (a, (1 : Fin 2))) = normalizedCapArc m (sourceSuccessor m (globalCycleDart m hm a)) :=
  alternatingArc_cap m 4 (globalCycleDart m hm) a

@[simp] theorem data_old_length (m : ℕ) (hm : 0 < m) (a : Fin 4) :
    (data m hm).length (finProdFinEquiv (a, (0 : Fin 2))) = oldArcLength m (globalCycleDart m hm a) :=
  alternatingLength_old m 4 (globalCycleDart m hm) a

@[simp] theorem data_cap_length (m : ℕ) (hm : 0 < m) (a : Fin 4) :
    (data m hm).length (finProdFinEquiv (a, (1 : Fin 2))) = capArcLength m (sourceSuccessor m (globalCycleDart m hm a)) :=
  alternatingLength_cap m 4 (globalCycleDart m hm) a
/-- Whole actual none circle: strict upper arc classification in its actual period clock. -/
theorem circle_height_gt_three_scaled_iff (m : ℕ) (hm : 0 < m) (t : ℝ)
    (ht : t ∈ Ico 0 (data m hm).period) :
    3 < actualSeifertCircle m hm none (Circle.exp (2 * Real.pi / (data m hm).period * t)) 1 ↔
      rightClock m hm < t ∧ t < leftClock m hm := by
  obtain ⟨i, hi⟩ := (data m hm).clock_cover t ht
  let s := t - (data m hm).clock i.val
  have hs : s ∈ Icc 0 ((data m hm).length i) := by
    have hh := hi.2
    rw [(data m hm).clock_succ, (data m hm).lengthAt_eq i.val i.isLt] at hh
    constructor <;> dsimp [s] <;> linarith [hi.1]
  have hc := circle_piece m hm i s hs
  have ha : (data m hm).clock i.val + s = t := by dsimp [s]; ring
  rw [ha] at hc
  rw [hc]
  obtain ⟨⟨a, b⟩, rfl⟩ := (finProdFinEquiv : Fin 4 × Fin 2 ≃ Fin 8).surjective i
  fin_cases b
  · erw [data_old_arc m hm a]
    erw [data_old_length m hm a] at hs
    rw [normalized_old_height_gt_three_iff m hm a s hs]
    by_cases ha' : a = 1
    · subst a
      simp only [true_and]
      dsimp [rightClock, leftClock, outerClock]
      norm_num [cutPiece, finProdFinEquiv] at ha ⊢
      constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
    · have hout := other_piece_clock_outside m hm _ (product_old_ne a ha') t hi
      simp only [ha', false_and]
      constructor
      · exact False.elim
      · intro h
        rcases hout with hO | hO <;> linarith [h.1, h.2]
  · erw [data_cap_arc m hm a]
    erw [data_cap_length m hm a] at hs
    have hl := normalized_cap_height_lt_three m _ s hs
    have hout := other_piece_clock_outside m hm _ (product_cap_ne a) t hi
    constructor
    · intro h; linarith
    · intro h
      rcases hout with hO | hO <;> linarith [h.1, h.2]

/-- The cutting line meets the entire actual none circle at exactly the two constructed clocks. -/
theorem circle_height_eq_three_scaled_iff (m : ℕ) (hm : 0 < m) (t : ℝ)
    (ht : t ∈ Ico 0 (data m hm).period) :
    actualSeifertCircle m hm none (Circle.exp (2 * Real.pi / (data m hm).period * t)) 1 = 3 ↔
      t = rightClock m hm ∨ t = leftClock m hm := by
  obtain ⟨i, hi⟩ := (data m hm).clock_cover t ht
  let s := t - (data m hm).clock i.val
  have hs : s ∈ Icc 0 ((data m hm).length i) := by
    have hh := hi.2
    rw [(data m hm).clock_succ, (data m hm).lengthAt_eq i.val i.isLt] at hh
    constructor <;> dsimp [s] <;> linarith [hi.1]
  have hc := circle_piece m hm i s hs
  have ha : (data m hm).clock i.val + s = t := by dsimp [s]; ring
  rw [ha] at hc
  rw [hc]
  obtain ⟨⟨a, b⟩, rfl⟩ := (finProdFinEquiv : Fin 4 × Fin 2 ≃ Fin 8).surjective i
  fin_cases b
  · erw [data_old_arc m hm a]
    erw [data_old_length m hm a] at hs
    rw [normalized_old_height_eq_three_iff m hm a s hs]
    by_cases ha' : a = 1
    · subst a
      simp only [true_and]
      dsimp [rightClock, leftClock, outerClock]
      norm_num [cutPiece, finProdFinEquiv] at ha ⊢
      constructor <;> rintro (h | h)
      · left; linarith
      · right; linarith
      · left; linarith
      · right; linarith
    · have hout := other_piece_clock_outside m hm _ (product_old_ne a ha') t hi
      simp only [ha', false_and]
      constructor
      · exact False.elim
      · rintro (h | h) <;> rcases hout with hO | hO <;> linarith [rightClock_lt_leftClock m hm]
  · erw [data_cap_arc m hm a]
    erw [data_cap_length m hm a] at hs
    have hl := normalized_cap_height_lt_three m _ s hs
    have hout := other_piece_clock_outside m hm _ (product_cap_ne a) t hi
    constructor
    · intro h; linarith
    · rintro (h | h) <;> rcases hout with hO | hO <;> linarith [rightClock_lt_leftClock m hm]


theorem circle_height_lt_three_scaled_iff (m : ℕ) (hm : 0 < m) (t : ℝ)
    (ht : t ∈ Ico 0 (data m hm).period) :
    actualSeifertCircle m hm none (Circle.exp (2 * Real.pi / (data m hm).period * t)) 1 < 3 ↔
      t < rightClock m hm ∨ leftClock m hm < t := by
  have he := circle_height_eq_three_scaled_iff m hm t ht
  have hg := circle_height_gt_three_scaled_iff m hm t ht
  constructor
  · intro h
    by_contra hn
    push Not at hn
    by_cases hR : t = rightClock m hm
    · linarith [he.mpr (Or.inl hR)]
    · by_cases hL : t = leftClock m hm
      · linarith [he.mpr (Or.inr hL)]
      · have hh := hg.mpr ⟨lt_of_le_of_ne hn.1 (Ne.symm hR), lt_of_le_of_ne hn.2 hL⟩
        linarith
  · intro h
    rcases lt_trichotomy (actualSeifertCircle m hm none (Circle.exp (2 * Real.pi / (data m hm).period * t)) 1) 3 with hl | hE | hh
    · exact hl
    · rcases he.mp hE with hC | hC <;> rcases h with h | h <;> linarith [rightClock_lt_leftClock m hm]
    · have hC := hg.mp hh
      rcases h with h | h <;> linarith [hC.1, hC.2]

/-- Exact Ico source representative for the actual assembled circle. -/
theorem scaled_exp_surjective_Ico (m : ℕ) (hm : 0 < m) (z : Circle) :
    ∃ t : ℝ, t ∈ Ico 0 (data m hm).period ∧
      Circle.exp (2 * Real.pi / (data m hm).period * t) = z := by
  obtain ⟨t, rfl⟩ := PeriodicCircleCurve.scaled_exp_surjective (data m hm).period_pos z
  let r := toIcoMod (data m hm).period_pos 0 t
  have hr : r ∈ Ico 0 (data m hm).period := by
    simpa only [zero_add] using toIcoMod_mem_Ico (data m hm).period_pos 0 t
  refine ⟨r, hr, ?_⟩
  apply (data m hm).circleCurve_injective
  rw [(data m hm).circleCurve_scaled_exp, (data m hm).circleCurve_scaled_exp,
    (data m hm).periodicCurve_eq_raw r ⟨hr.1, hr.2.le⟩]
  rfl

theorem scaled_exp_injOn_Ico (m : ℕ) (hm : 0 < m) :
    InjOn (fun t => Circle.exp (2 * Real.pi / (data m hm).period * t)) (Ico 0 (data m hm).period) := by
  intro t ht v hv heq
  apply (data m hm).rawCurve_injOn ht hv
  have he := congrArg (data m hm).circleCurve heq
  simpa only [(data m hm).circleCurve_scaled_exp,
    (data m hm).periodicCurve_eq_raw t ⟨ht.1, ht.2.le⟩,
    (data m hm).periodicCurve_eq_raw v ⟨hv.1, hv.2.le⟩] using he

theorem spatialCurve_smooth (m : ℕ) (hm : 0 < m) :
    ContMDiff (𝓡 1) 𝓘(ℝ, Space) ∞ (spatialCurve m hm) :=
  PlanarLift.lift_contMDiff (actualSeifertCircle_isSmoothEmbedding m hm none).1.contMDiff contMDiff_const

theorem spatialCurve_isSmoothEmbedding (m : ℕ) (hm : 0 < m) :
    Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, Space) ∞ (spatialCurve m hm) := by
  have hp := actualSeifertCircle_isSmoothEmbedding m hm none
  refine ⟨circle_isImmersion_of_isDiffImmersionAt (spatialCurve_smooth m hm) ?_, ?_⟩
  · exact PlanarLift.lift_isDiffImmersionAt hp.1.contMDiff contMDiff_const
      (hp.1.isDiffImmersionAt (by simp))
  · exact (PlanarLift.lift_isClosedEmbedding hp.1.contMDiff contMDiff_const
      (fun z w hne heq => False.elim (hne (hp.2.injective heq)))).isEmbedding

@[simp] theorem spatialCurve_height (m : ℕ) (hm : 0 < m) (z : Circle) : spatialCurve m hm z 2 = 0 := rfl

/-- Actual positive clock speed.  It is the derivative of the genuine arclength diffeomorphism,
not a Pi-norm approximation or an assumed unit-speed value. -/
def outerClockSpeed (m : ℕ) (hm : 0 < m) (v : ℝ) : ℝ :=
  deriv (oldArcClock m (outerDart m hm) : ℝ → ℝ) (outerParameter m hm v) /
    (oldClockEnd m (outerDart m hm) - oldClockStart m (outerDart m hm))

theorem outerClock_smooth (m : ℕ) (hm : 0 < m) : ContDiff ℝ ∞ (outerClock m hm) := by
  have hC : ContDiff ℝ ∞ (oldArcClock m (outerDart m hm) : ℝ → ℝ) :=
    (oldArcClock m (outerDart m hm)).contMDiff.contDiff
  exact contDiff_const.add (hC.comp ((contDiff_id.sub contDiff_const).div_const _))

theorem outerClock_hasDerivAt (m : ℕ) (hm : 0 < m) (v : ℝ) :
    HasDerivAt (outerClock m hm) (outerClockSpeed m hm v) v := by
  have hC : HasDerivAt (oldArcClock m (outerDart m hm) : ℝ → ℝ)
      (deriv (oldArcClock m (outerDart m hm) : ℝ → ℝ) (outerParameter m hm v)) (outerParameter m hm v) :=
    (((oldArcClock m (outerDart m hm)).contMDiff.contDiff).differentiable (by simp)
      (outerParameter m hm v)).hasDerivAt
  have hP := ((hasDerivAt_id v).sub_const (oldClockStart m (outerDart m hm))).div_const
    (oldClockEnd m (outerDart m hm) - oldClockStart m (outerDart m hm))
  simpa only [outerClock, outerArcClock, outerParameter, outerClockSpeed, Function.comp_def,
    smul_eq_mul, one_div, div_eq_mul_inv, one_mul, mul_comm] using! (hC.scomp v hP).const_add ((data m hm).clock cutPiece.val)

theorem outerClockSpeed_pos (m : ℕ) (hm : 0 < m) (v : ℝ) : 0 < outerClockSpeed m hm v := by
  apply div_pos
  · exact RegularArcClock.arcClock_deriv_pos _ _ _ _ _ _
  · exact sub_pos.mpr (oldClock_start_lt_end m (outerDart m hm))

/-- Actual physical-clock test source used for both cut velocities. -/
def cutSource (m : ℕ) (hm : 0 < m) (v : ℝ) : Circle :=
  Circle.exp (2 * Real.pi / (data m hm).period * outerClock m hm v)

theorem cutSource_smooth (m : ℕ) (hm : 0 < m) : ContMDiff 𝓘(ℝ, ℝ) (𝓡 1) ∞ (cutSource m hm) :=
  (PeriodicCircleCurve.scaled_exp_contMDiff (data m hm).period).comp (outerClock_smooth m hm).contMDiff

def rightPoint (m : ℕ) (hm : 0 < m) : Circle := cutSource m hm (rightCutClock m)
def leftPoint (m : ℕ) (hm : 0 < m) : Circle := cutSource m hm (leftCutClock m)

theorem rightPoint_ne_leftPoint (m : ℕ) (hm : 0 < m) : rightPoint m hm ≠ leftPoint m hm := by
  intro h
  have he := scaled_exp_injOn_Ico m hm (rightClock_mem_Ico m hm) (leftClock_mem_Ico m hm) h
  exact (rightClock_lt_leftClock m hm).ne he

theorem clockCurve_eq_raw_Ico (m : ℕ) (v : ℝ) (hv : v ∈ Ico 0 (period m)) :
    clockCurve m v = rawProjected m v := by
  rw [clockCurve_eq_periodize]
  exact PeriodicCircleCurve.periodize_eq_on_Ico (period_pos m) (rawProjected m) hv

/-- The true y derivative at the right cut, in the displayed physical-clock source. -/
theorem spatialCurve_cutSource_height_hasDerivAt_right (m : ℕ) (hm : 0 < m) :
    HasDerivAt (fun v => spatialCurve m hm (cutSource m hm v) 1) 1 (rightCutClock m) := by
  have hd : HasDerivAt (fun v : ℝ => 3 + (v - rightCutClock m)) 1 (rightCutClock m) := by
    simpa using ((hasDerivAt_id (rightCutClock m)).sub_const (rightCutClock m)).const_add 3
  apply hd.congr_of_eventuallyEq
  have hv := rightCutClock_mem_outer m hm
  filter_upwards [Ioo_mem_nhds hv.1 hv.2,
    Ioo_mem_nhds (by linarith : rightCutClock m - 1 / 2 < rightCutClock m)
      (by linarith : rightCutClock m < rightCutClock m + 1 / 2)] with v hv hc
  change actualSeifertCircle m hm none (cutSource m hm v) 1 = _
  rw [cutSource, circle_outerClock m hm v ⟨hv.1.le, hv.2.le⟩,
    clockCurve_eq_raw_Ico m v (right_cut_collar_mem_Ico m v ⟨hc.1.le, hc.2.le⟩),
    raw_right_cut_collar m v ⟨hc.1.le, hc.2.le⟩]
  rfl

theorem spatialCurve_cutSource_height_hasDerivAt_left (m : ℕ) (hm : 0 < m) :
    HasDerivAt (fun v => spatialCurve m hm (cutSource m hm v) 1) (-1) (leftCutClock m) := by
  have hd : HasDerivAt (fun v : ℝ => 3 - (v - leftCutClock m)) (-1) (leftCutClock m) := by
    simpa using ((hasDerivAt_id (leftCutClock m)).sub_const (leftCutClock m)).const_sub 3
  apply hd.congr_of_eventuallyEq
  have hv := leftCutClock_mem_outer m hm
  filter_upwards [Ioo_mem_nhds hv.1 hv.2,
    Ioo_mem_nhds (by linarith : leftCutClock m - 1 / 2 < leftCutClock m)
      (by linarith : leftCutClock m < leftCutClock m + 1 / 2)] with v hv hc
  change actualSeifertCircle m hm none (cutSource m hm v) 1 = _
  rw [cutSource, circle_outerClock m hm v ⟨hv.1.le, hv.2.le⟩,
    clockCurve_eq_raw_Ico m v (left_cut_collar_mem_Ico m v ⟨hc.1.le, hc.2.le⟩),
    raw_left_cut_collar m v ⟨hc.1.le, hc.2.le⟩]
  rfl

end KnotHolonomy.Family.DoubleTwistSeifertGlobalBridgeCut