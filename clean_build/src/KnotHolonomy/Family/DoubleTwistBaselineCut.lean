import KnotHolonomy.Family.DoubleTwistLCapUnwind

/-!
# Actual y=3 cuts of the closed baseline polygon

The two cut clocks lie on the actual outer vertical runs. Every source run and
rounded corner is evaluated to prove the global height sign, without assuming
global monotonicity of the polygon or its rounding weights.
-/
noncomputable section
open Set Function Filter Topology Manifold
open scoped Manifold ContDiff BigOperators
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
namespace KnotHolonomy.Family.DoubleTwistBaselineCut
open SmoothTwistBox DoubleTwistLayout DoubleTwistCurve DoubleTwistEmbedding
open DoubleTwistPieceData DoubleTwistIntervals DoubleTwistPieceSeparation
open DoubleTwistProjection DoubleTwistProjectionRegular DoubleTwistLCapUnwind
attribute [local instance] Classical.propDecidable

/-- Actual right upward outer vertical cut clock. -/
def rightCutClock (m : ℕ) : ℝ := 6 * width m + 33

/-- Actual left downward outer vertical cut clock. -/
def leftCutClock (m : ℕ) : ℝ := 8 * width m + 45

theorem rightCutClock_pos (m : ℕ) : 0 < rightCutClock m := by
  have hA := width_ge_two m
  dsimp [rightCutClock]
  linarith

theorem rightCutClock_lt_leftCutClock (m : ℕ) : rightCutClock m < leftCutClock m := by
  have hA := width_ge_two m
  dsimp [rightCutClock, leftCutClock]
  linarith

theorem leftCutClock_lt_period (m : ℕ) : leftCutClock m < period m := by
  dsimp [leftCutClock, period]
  linarith

theorem rightCutClock_mem_Ico (m : ℕ) : rightCutClock m ∈ Ico 0 (period m) :=
  ⟨(rightCutClock_pos m).le, (rightCutClock_lt_leftCutClock m).trans (leftCutClock_lt_period m)⟩

theorem leftCutClock_mem_Ico (m : ℕ) : leftCutClock m ∈ Ico 0 (period m) :=
  ⟨((rightCutClock_pos m).trans (rightCutClock_lt_leftCutClock m)).le, leftCutClock_lt_period m⟩

/-- Entire actual collar around the right cut stays on its original affine run. -/
theorem right_cut_collar_mem_run (m : ℕ) (t : ℝ)
    (ht : t ∈ Icc (rightCutClock m - 1 / 2) (rightCutClock m + 1 / 2)) :
    t ∈ runInterval m 5 := by
  norm_num [rightCutClock, runInterval, runStart, runEnd, cornerStart, cornerEnd,
    cornerTime, radius] at ht ⊢
  constructor <;> linarith [ht.1, ht.2]

/-- Entire actual collar around the left cut stays on its original affine run. -/
theorem left_cut_collar_mem_run (m : ℕ) (t : ℝ)
    (ht : t ∈ Icc (leftCutClock m - 1 / 2) (leftCutClock m + 1 / 2)) :
    t ∈ runInterval m 7 := by
  norm_num [leftCutClock, runInterval, runStart, runEnd, cornerStart, cornerEnd,
    cornerTime, radius] at ht ⊢
  constructor <;> linarith [ht.1, ht.2]

theorem right_cut_collar_mem_Ico (m : ℕ) (t : ℝ)
    (ht : t ∈ Icc (rightCutClock m - 1 / 2) (rightCutClock m + 1 / 2)) :
    t ∈ Ico 0 (period m) := by
  have hA := width_ge_two m
  norm_num [rightCutClock] at ht
  dsimp [period]
  constructor <;> linarith [ht.1, ht.2]

theorem left_cut_collar_mem_Ico (m : ℕ) (t : ℝ)
    (ht : t ∈ Icc (leftCutClock m - 1 / 2) (leftCutClock m + 1 / 2)) :
    t ∈ Ico 0 (period m) := by
  have hA := width_ge_two m
  norm_num [leftCutClock] at ht
  dsimp [period]
  constructor <;> linarith [ht.1, ht.2]

/-- Literal full spatial source collar at the right cut. -/
theorem baseline_right_cut_collar (m : ℕ) (t : ℝ)
    (ht : t ∈ Icc (rightCutClock m - 1 / 2) (rightCutClock m + 1 / 2)) :
    baseline m t = ![2 * width m + 7, 3 + (t - rightCutClock m), 0] := by
  rw [DoubleTwistPieceEvaluations.baseline_eq_runAffine m 5 t (right_cut_collar_mem_run m t ht)]
  ext a
  fin_cases a
  · rfl
  · change t - 6 * width m - 30 = 3 + (t - (6 * width m + 33))
    ring
  · rfl

/-- Literal full spatial source collar at the left cut. -/
theorem baseline_left_cut_collar (m : ℕ) (t : ℝ)
    (ht : t ∈ Icc (leftCutClock m - 1 / 2) (leftCutClock m + 1 / 2)) :
    baseline m t = ![-3, 3 - (t - leftCutClock m), 0] := by
  rw [DoubleTwistPieceEvaluations.baseline_eq_runAffine m 7 t (left_cut_collar_mem_run m t ht)]
  ext a
  fin_cases a
  · rfl
  · change 8 * width m + 48 - t = 3 - (t - (8 * width m + 45))
    ring
  · rfl

/-- Exact global source sign of the actual rounded polygon above the cutting plane. -/
theorem baseline_height_gt_three_iff (m : ℕ) (t : ℝ) (ht : t ∈ Ico 0 (period m)) :
    3 < baseline m t 1 ↔ rightCutClock m < t ∧ t < leftCutClock m := by
  have hA := width_ge_two m
  rcases source_interval_cover m t ht with ⟨r, hr⟩ | ⟨i, hi⟩
  · rw [DoubleTwistPieceEvaluations.baseline_eq_runAffine m r t hr]
    fin_cases r
    all_goals norm_num [runAffine, rightCutClock, leftCutClock, runInterval,
      runStart, runEnd, cornerStart, cornerEnd, cornerTime, radius, period] at hr ⊢
    · intro h
      linarith [hr.2]
    · constructor
      · intro h
        exfalso
        linarith [hr.1]
      · intro h
        exfalso
        linarith [hr.2, h.1]
    · intro h
      linarith [hr.2]
    · constructor
      · intro h
        exfalso
        linarith [hr.1]
      · intro h
        exfalso
        linarith [hr.2, h.1]
    · intro h
      linarith [hr.2]
    · constructor
      · intro h
        constructor <;> linarith [hr.1, hr.2]
      · intro h
        linarith [h.1]
    · constructor <;> linarith [hr.1, hr.2]
    · constructor
      · intro h
        constructor <;> linarith [hr.1, hr.2]
      · intro h
        linarith [h.2]
    · intro h
      linarith [hr.1]
  · have he : baseline m t = cornerCurve m i t := DoubleTwistPieceEvaluations.baseline_eq_corner m i t hi
    rw [he]
    have hy := (DoubleTwistRegions.mem_cornerCube_iff m i _).mp (cornerCurve_mem_cornerCube m i t hi) 1
    fin_cases i
    all_goals norm_num [cornerPoint, radius, rightCutClock, leftCutClock] at hy ⊢
    all_goals norm_num [rightCutClock, leftCutClock, cornerInterval, cornerStart,
      cornerEnd, cornerTime, radius] at hi
    all_goals constructor <;> intro h <;> first
      | (constructor <;> linarith [hi.1, hi.2])
      | (exfalso; linarith [hy.1, hy.2])
      | linarith [hy.1, hy.2]

/-- The cutting plane meets the entire actual source clock at exactly two clocks. -/
theorem baseline_height_eq_three_iff (m : ℕ) (t : ℝ) (ht : t ∈ Ico 0 (period m)) :
    baseline m t 1 = 3 ↔ t = rightCutClock m ∨ t = leftCutClock m := by
  have hA := width_ge_two m
  constructor
  · intro h
    rcases source_interval_cover m t ht with ⟨r, hr⟩ | ⟨i, hi⟩
    · rw [DoubleTwistPieceEvaluations.baseline_eq_runAffine m r t hr] at h
      fin_cases r
      all_goals norm_num [runAffine] at h
      all_goals norm_num [runInterval, runStart, runEnd, cornerStart, cornerEnd, cornerTime, radius] at hr
      · exfalso
        linarith [hr.1]
      · exfalso
        linarith [hr.1]
      · left
        dsimp [rightCutClock]
        linarith
      · right
        dsimp [leftCutClock]
        linarith
    · have he : baseline m t = cornerCurve m i t := DoubleTwistPieceEvaluations.baseline_eq_corner m i t hi
      rw [he] at h
      have hy := (DoubleTwistRegions.mem_cornerCube_iff m i _).mp (cornerCurve_mem_cornerCube m i t hi) 1
      fin_cases i
      all_goals norm_num [cornerPoint, radius] at hy h
      all_goals (exfalso; linarith [hy.1, hy.2])
  · rintro (rfl | rfl)
    · rw [baseline_right_cut_collar m _ (by constructor <;> linarith)]
      norm_num
    · rw [baseline_left_cut_collar m _ (by constructor <;> linarith)]
      norm_num

/-- The complete complementary source arc lies strictly below the plane. -/
theorem baseline_height_lt_three_iff (m : ℕ) (t : ℝ) (ht : t ∈ Ico 0 (period m)) :
    baseline m t 1 < 3 ↔ t < rightCutClock m ∨ leftCutClock m < t := by
  have hg := baseline_height_gt_three_iff m t ht
  have he := baseline_height_eq_three_iff m t ht
  have hRL := rightCutClock_lt_leftCutClock m
  constructor
  · intro h
    by_contra hn
    push Not at hn
    by_cases hR : t = rightCutClock m
    · have hy := he.mpr (Or.inl hR)
      linarith
    · by_cases hL : t = leftCutClock m
      · have hy := he.mpr (Or.inr hL)
        linarith
      · have hy := hg.mpr ⟨lt_of_le_of_ne hn.1 (Ne.symm hR), lt_of_le_of_ne hn.2 hL⟩
        linarith
  · intro h
    rcases lt_trichotomy (baseline m t 1) 3 with hl | heq | hh
    · exact hl
    · have hc := he.mp heq
      rcases h with h | h <;> rcases hc with hc | hc <;> linarith
    · have hc := hg.mp hh
      rcases h with h | h <;> linarith [hc.1, hc.2]

/-- Actual scaled-angle value of the right cut. -/
def rightCutAngle (m : ℕ) : ℝ := 2 * Real.pi / period m * rightCutClock m

def leftCutAngle (m : ℕ) : ℝ := 2 * Real.pi / period m * leftCutClock m

def rightCutPoint (m : ℕ) : Circle := Circle.exp (rightCutAngle m)

def leftCutPoint (m : ℕ) : Circle := Circle.exp (leftCutAngle m)

theorem rightCutAngle_pos (m : ℕ) : 0 < rightCutAngle m :=
  mul_pos (div_pos (by positivity) (period_pos m)) (rightCutClock_pos m)

theorem rightCutAngle_lt_leftCutAngle (m : ℕ) : rightCutAngle m < leftCutAngle m :=
  mul_lt_mul_of_pos_left (rightCutClock_lt_leftCutClock m) (div_pos (by positivity) (period_pos m))

theorem leftCutAngle_lt_two_pi (m : ℕ) : leftCutAngle m < 2 * Real.pi := by
  calc
    _ < 2 * Real.pi / period m * period m :=
      mul_lt_mul_of_pos_left (leftCutClock_lt_period m) (div_pos (by positivity) (period_pos m))
    _ = 2 * Real.pi := div_mul_cancel₀ _ (period_pos m).ne'

/-- The actual curve point at the right cut is its literal physical coordinate vector. -/
theorem baselineCurve_rightCutPoint (m : ℕ) :
    baselineCurve m (rightCutPoint m) = ![2 * width m + 7, 3, 0] := by
  rw [rightCutPoint, rightCutAngle, baselineCurve_scaled_exp m _ (rightCutClock_mem_Ico m),
    baseline_right_cut_collar m _ (by constructor <;> linarith)]
  simp

theorem baselineCurve_leftCutPoint (m : ℕ) :
    baselineCurve m (leftCutPoint m) = ![-3, 3, 0] := by
  rw [leftCutPoint, leftCutAngle, baselineCurve_scaled_exp m _ (leftCutClock_mem_Ico m),
    baseline_left_cut_collar m _ (by constructor <;> linarith)]
  simp

theorem rightCutPoint_ne_leftCutPoint (m : ℕ) : rightCutPoint m ≠ leftCutPoint m := by
  intro he
  have hc := scaled_exp_injOn_Ico m (rightCutClock_mem_Ico m) (leftCutClock_mem_Ico m) he
  exact (rightCutClock_lt_leftCutClock m).ne hc

/-- The cutting plane meets the entire actual Circle at exactly the two source points. -/
theorem baselineCurve_height_eq_three_iff (m : ℕ) (z : Circle) :
    baselineCurve m z 1 = 3 ↔ z = rightCutPoint m ∨ z = leftCutPoint m := by
  obtain ⟨t, ht, hz⟩ := scaled_exp_surjective_Ico m z
  rw [← hz, baselineCurve_scaled_exp m t ht, baseline_height_eq_three_iff m t ht]
  constructor
  · rintro (rfl | rfl)
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (h | h)
    · exact Or.inl (scaled_exp_injOn_Ico m ht (rightCutClock_mem_Ico m) h)
    · exact Or.inr (scaled_exp_injOn_Ico m ht (leftCutClock_mem_Ico m) h)

/-- The complete upper Circle branch is the actual short open source arc between the cuts. -/
theorem baselineCurve_height_gt_three_iff (m : ℕ) (z : Circle) :
    3 < baselineCurve m z 1 ↔
      ∃ t ∈ Ioo (rightCutClock m) (leftCutClock m), z = Circle.exp (2 * Real.pi / period m * t) := by
  constructor
  · intro h
    obtain ⟨t, ht, hz⟩ := scaled_exp_surjective_Ico m z
    refine ⟨t, ?_, hz.symm⟩
    rw [← hz, baselineCurve_scaled_exp m t ht] at h
    exact (baseline_height_gt_three_iff m t ht).mp h
  · rintro ⟨t, ht, rfl⟩
    have ht' : t ∈ Ico 0 (period m) :=
      ⟨((rightCutClock_pos m).trans ht.1).le, ht.2.trans (leftCutClock_lt_period m)⟩
    rw [baselineCurve_scaled_exp m t ht']
    exact (baseline_height_gt_three_iff m t ht').mpr ht

/-- Exact complementary Circle branch, expressed in its unique fundamental source clock. -/
theorem baselineCurve_height_lt_three_iff (m : ℕ) (z : Circle) :
    baselineCurve m z 1 < 3 ↔
      ∃ t ∈ Ico 0 (period m), (t < rightCutClock m ∨ leftCutClock m < t) ∧
        z = Circle.exp (2 * Real.pi / period m * t) := by
  constructor
  · intro h
    obtain ⟨t, ht, hz⟩ := scaled_exp_surjective_Ico m z
    refine ⟨t, ht, ?_, hz.symm⟩
    rw [← hz, baselineCurve_scaled_exp m t ht] at h
    exact (baseline_height_lt_three_iff m t ht).mp h
  · rintro ⟨t, ht, h, rfl⟩
    rw [baselineCurve_scaled_exp m t ht]
    exact (baseline_height_lt_three_iff m t ht).mpr h

/-- Exact real-clock source collar of the actual descended Circle curve. -/
theorem baselineCurve_right_cut_collar (m : ℕ) (t : ℝ)
    (ht : t ∈ Icc (rightCutClock m - 1 / 2) (rightCutClock m + 1 / 2)) :
    baselineCurve m (Circle.exp (2 * Real.pi / period m * t)) =
      ![2 * width m + 7, 3 + (t - rightCutClock m), 0] := by
  rw [baselineCurve_scaled_exp m t (right_cut_collar_mem_Ico m t ht)]
  exact baseline_right_cut_collar m t ht

theorem baselineCurve_left_cut_collar (m : ℕ) (t : ℝ)
    (ht : t ∈ Icc (leftCutClock m - 1 / 2) (leftCutClock m + 1 / 2)) :
    baselineCurve m (Circle.exp (2 * Real.pi / period m * t)) = ![-3, 3 - (t - leftCutClock m), 0] := by
  rw [baselineCurve_scaled_exp m t (left_cut_collar_mem_Ico m t ht)]
  exact baseline_left_cut_collar m t ht

/-- The true raw baseline has upward y derivative at the actual right cut. -/
theorem baseline_height_hasDerivAt_right (m : ℕ) :
    HasDerivAt (fun t : ℝ => baseline m t 1) 1 (rightCutClock m) := by
  have hd : HasDerivAt (fun t : ℝ => 3 + (t - rightCutClock m)) 1 (rightCutClock m) := by
    simpa using ((hasDerivAt_id (rightCutClock m)).sub_const (rightCutClock m)).const_add 3
  apply hd.congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds (by linarith : rightCutClock m - 1 / 2 < rightCutClock m)
    (by linarith : rightCutClock m < rightCutClock m + 1 / 2)] with t ht
  rw [baseline_right_cut_collar m t ⟨ht.1.le, ht.2.le⟩]
  rfl

/-- The true raw baseline has downward y derivative at the actual left cut. -/
theorem baseline_height_hasDerivAt_left (m : ℕ) :
    HasDerivAt (fun t : ℝ => baseline m t 1) (-1) (leftCutClock m) := by
  have hd : HasDerivAt (fun t : ℝ => 3 - (t - leftCutClock m)) (-1) (leftCutClock m) := by
    simpa using ((hasDerivAt_id (leftCutClock m)).sub_const (leftCutClock m)).const_sub 3
  apply hd.congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds (by linarith : leftCutClock m - 1 / 2 < leftCutClock m)
    (by linarith : leftCutClock m < leftCutClock m + 1 / 2)] with t ht
  rw [baseline_left_cut_collar m t ⟨ht.1.le, ht.2.le⟩]
  rfl

/-- Actual descended Circle curve, expressed in real source clocks, has derivative +1. -/
theorem baselineCurve_clock_height_hasDerivAt_right (m : ℕ) :
    HasDerivAt (fun t : ℝ => baselineCurve m (Circle.exp (2 * Real.pi / period m * t)) 1)
      1 (rightCutClock m) := by
  apply (baseline_height_hasDerivAt_right m).congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds (rightCutClock_pos m) (rightCutClock_mem_Ico m).2] with t ht
  rw [baselineCurve_scaled_exp m t ⟨ht.1.le, ht.2⟩]

theorem baselineCurve_clock_height_hasDerivAt_left (m : ℕ) :
    HasDerivAt (fun t : ℝ => baselineCurve m (Circle.exp (2 * Real.pi / period m * t)) 1)
      (-1) (leftCutClock m) := by
  apply (baseline_height_hasDerivAt_left m).congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds ((rightCutClock_pos m).trans (rightCutClock_lt_leftCutClock m))
    (leftCutClock_lt_period m)] with t ht
  rw [baselineCurve_scaled_exp m t ⟨ht.1.le, ht.2⟩]

/-- True angular derivative of the right Circle branch includes the actual source-clock scale. -/
theorem baselineCurve_angular_height_hasDerivAt_right (m : ℕ) :
    HasDerivAt (fun s : ℝ => baselineCurve m (rightCutPoint m * Circle.exp s) 1)
      (clockScale m) 0 := by
  have hc : HasDerivAt (fun s : ℝ => rightCutClock m + clockScale m * s) (clockScale m) 0 := by
    convert (hasDerivAt_const 0 (rightCutClock m)).add ((hasDerivAt_id 0).const_mul (clockScale m)) using 1 <;> first | rfl | simp
  have hd := (baselineCurve_clock_height_hasDerivAt_right m).scomp_of_eq 0 hc (by simp)
  have he : (fun s : ℝ => baselineCurve m
      (Circle.exp (2 * Real.pi / period m * (rightCutClock m + clockScale m * s))) 1) =
      (fun s : ℝ => baselineCurve m (rightCutPoint m * Circle.exp s) 1) := by
    funext s
    rw [rightCutPoint, rightCutAngle, ← Circle.exp_add]
    congr 2
    dsimp [clockScale]
    field_simp [(period_pos m).ne', Real.pi_ne_zero]
  simpa only [Function.comp_def, smul_eq_mul, mul_one, zero_mul, add_zero, he] using hd

/-- True angular derivative of the left Circle branch has the opposite source orientation. -/
theorem baselineCurve_angular_height_hasDerivAt_left (m : ℕ) :
    HasDerivAt (fun s : ℝ => baselineCurve m (leftCutPoint m * Circle.exp s) 1)
      (-clockScale m) 0 := by
  have hc : HasDerivAt (fun s : ℝ => leftCutClock m + clockScale m * s) (clockScale m) 0 := by
    convert (hasDerivAt_const 0 (leftCutClock m)).add ((hasDerivAt_id 0).const_mul (clockScale m)) using 1 <;> first | rfl | simp
  have hd := (baselineCurve_clock_height_hasDerivAt_left m).scomp_of_eq 0 hc (by simp)
  have he : (fun s : ℝ => baselineCurve m
      (Circle.exp (2 * Real.pi / period m * (leftCutClock m + clockScale m * s))) 1) =
      (fun s : ℝ => baselineCurve m (leftCutPoint m * Circle.exp s) 1) := by
    funext s
    rw [leftCutPoint, leftCutAngle, ← Circle.exp_add]
    congr 2
    dsimp [clockScale]
    field_simp [(period_pos m).ne', Real.pi_ne_zero]
  simpa only [Function.comp_def, smul_eq_mul, mul_neg, mul_one, zero_mul, add_zero, he] using hd

end KnotHolonomy.Family.DoubleTwistBaselineCut




