import KnotHolonomy.Family.DoubleTwistPieceData

/-!
# Actual evaluations of the double-twist curve on its source pieces

The finite source clocks determine which smooth hinge terms have reached
an affine collar. The actual strand corrections are later reduced on these
same intervals. No curve-piece evaluation identity is an input certificate.
-/

noncomputable section
open Set
open scoped BigOperators
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

namespace KnotHolonomy.Family.DoubleTwistPieceEvaluations
open SmoothTwistBox SmoothRoundedCorner DoubleTwistLayout DoubleTwistIntervals DoubleTwistCurve
open DoubleTwistPieceData

/-- On an actual run, precisely the earlier smooth hinges are affine. -/
theorem outgoingWeight_on_run (m : ℕ) (r : Fin 9) (i : Fin 8) (t : ℝ)
    (ht : t ∈ runInterval m r) :
    outgoingWeight radius (t - cornerTime m i) =
      if i.val < r.val then t - cornerTime m i else 0 := by
  split_ifs with hir
  · apply outgoingWeight_right radius_pos
    have hk : (cornerPiece i).succ ≤ (runPiece r).castSucc := by
      change 2 * i.val + 1 + 1 ≤ 2 * r.val
      omega
    have hclock : cornerEnd m i ≤ runStart m r := by
      simpa using (boundaryTime_strictMono m).monotone hk
    have hlo := ht.1
    dsimp [cornerEnd] at hclock
    linarith
  · apply outgoingWeight_left radius_pos
    have hk : (runPiece r).succ ≤ (cornerPiece i).castSucc := by
      change 2 * r.val + 1 ≤ 2 * i.val + 1
      omega
    have hclock : runEnd m r ≤ cornerStart m i := by
      simpa using (boundaryTime_strictMono m).monotone hk
    have hhi := ht.2
    dsimp [cornerStart] at hclock
    linarith

/-- On an actual corner, earlier hinges are affine and later hinges vanish. -/
theorem outgoingWeight_on_corner (m : ℕ) (i j : Fin 8) (t : ℝ)
    (ht : t ∈ cornerInterval m i) :
    outgoingWeight radius (t - cornerTime m j) =
      if j < i then t - cornerTime m j
      else if j = i then outgoingWeight radius (t - cornerTime m i) else 0 := by
  split_ifs with hji heq
  · apply outgoingWeight_right radius_pos
    have hgap := cornerTime_gap m j i hji
    have hlo := ht.1
    dsimp [cornerStart, radius] at hlo ⊢
    linarith
  · subst j
    rfl
  · apply outgoingWeight_left radius_pos
    have hij : i < j := by omega
    have hgap := cornerTime_gap m i j hij
    have hhi := ht.2
    dsimp [cornerEnd, radius] at hhi ⊢
    linarith

/-- The actual polygon sum on a run is its finite affine hinge prefix. -/
theorem baseline_eq_run_prefix (m : ℕ) (r : Fin 9) (t : ℝ)
    (ht : t ∈ runInterval m r) :
    baseline m t = startPoint + t • runVelocity 0 +
      ∑ i : Fin 8, (if i.val < r.val then t - cornerTime m i else 0) • velocityJump i := by
  unfold baseline
  simp_rw [outgoingWeight_on_run m r _ t ht]

/-- Finite hinge-prefix arithmetic recovers the actual rounded corner formula. -/
theorem baseline_eq_corner (m : ℕ) (i : Fin 8) (t : ℝ)
    (ht : t ∈ cornerInterval m i) :
    baseline m t = corner radius (cornerPoint m i)
      (runVelocity i.castSucc) (runVelocity i.succ) (t - cornerTime m i) := by
  have hs : (∑ j : Fin 8, outgoingWeight radius (t - cornerTime m j) • velocityJump j) =
      ∑ j : Fin 8, (if j < i then t - cornerTime m j
        else if j = i then outgoingWeight radius (t - cornerTime m i) else 0) • velocityJump j := by
    apply Finset.sum_congr rfl
    intro j _
    rw [outgoingWeight_on_corner m i j t ht]
  unfold baseline
  rw [hs, corner_eq_hinge]
  fin_cases i <;> ext j <;> fin_cases j <;>
    simp [Fin.sum_univ_succ, startPoint, runVelocity, velocityJump, cornerPoint, cornerTime] <;>
    ring

/-- The source-run bookkeeping of the four literal box traversals. -/
abbrev activeRunBox (r : Fin 9) (b : Fin 4) : Prop :=
  (r = 0 ∧ b = 0) ∨ (r = 2 ∧ (b = 1 ∨ b = 2)) ∨ (r = 4 ∧ b = 3)

/-- Every rounded corner lies in an actual zero collar of every twist correction. -/
theorem correction_on_corner_zero (m : ℕ) (i : Fin 8) (b : Fin 4) (t : ℝ)
    (ht : t ∈ cornerInterval m i) :
    correction m (boxLabel b) (boxParameter m b t) = 0 := by
  have hA := width_ge_two m
  have hlo := ht.1
  have hhi := ht.2
  have hc : t ≤ boxStart m b + 1 ∨ boxStart m b + width m - 1 ≤ t := by
    fin_cases i <;> fin_cases b
    all_goals norm_num [cornerStart, cornerEnd, cornerTime, radius, boxStart] at hlo hhi ⊢
    all_goals first | (left; linarith) | (right; linarith)
  apply correction_zero_collar
  rcases hc with hc | hc
  · exact boxParameter_before m b t hc
  · exact boxParameter_after m b t hc

/-- On a run, all boxes outside its literal active list have zero collar correction. -/
theorem correction_on_run_zero (m : ℕ) (r : Fin 9) (b : Fin 4) (t : ℝ)
    (ht : t ∈ runInterval m r) (hb : ¬ activeRunBox r b) :
    correction m (boxLabel b) (boxParameter m b t) = 0 := by
  have hA := width_ge_two m
  have hlo := ht.1
  have hhi := ht.2
  have hc : t ≤ boxStart m b + 1 ∨ boxStart m b + width m - 1 ≤ t := by
    fin_cases r <;> fin_cases b
    all_goals norm_num [activeRunBox] at hb
    all_goals norm_num [runStart, runEnd, cornerStart, cornerEnd, cornerTime,
      radius, period, boxStart] at hlo hhi ⊢
    all_goals first | (left; linarith) | (right; linarith)
  apply correction_zero_collar
  rcases hc with hc | hc
  · exact boxParameter_before m b t hc
  · exact boxParameter_after m b t hc

/-- The full correction sum reduces to the actual active boxes on each source run. -/
theorem sum_corrections_on_run (m : ℕ) (r : Fin 9) (t : ℝ)
    (ht : t ∈ runInterval m r) :
    (∑ b : Fin 4, correction m (boxLabel b) (boxParameter m b t)) =
      ∑ b : Fin 4, if activeRunBox r b then
        correction m (boxLabel b) (boxParameter m b t) else 0 := by
  classical
  apply Finset.sum_congr rfl
  intro b _
  split_ifs with hb
  · rfl
  · exact correction_on_run_zero m r b t ht hb

private theorem boxParameter_eq_vector (m : ℕ) (b : Fin 4) (t : ℝ) :
    boxParameter m b t =
      (![t - 1, 3 * width m + 9 - t, 4 * width m + 13 - t,
        t - 5 * width m - 25] : Fin 4 → ℝ) b := by
  fin_cases b <;>
    simp [boxParameter, boxOrientation, boxStart, boxPhaseStart] <;> ring
/-- Actual finite hinge-prefix arithmetic gives each of the nine literal affine runs. -/
theorem baseline_eq_runAffine (m : ℕ) (r : Fin 9) (t : ℝ)
    (ht : t ∈ runInterval m r) : baseline m t = runAffine m r t := by
  rw [baseline_eq_run_prefix m r t ht]
  fin_cases r <;> ext j <;> fin_cases j <;>
    simp [runAffine, Fin.sum_univ_succ, startPoint, runVelocity, velocityJump,
      cornerTime, period] <;> ring

/-- The actual four-box sum is exactly the prescribed correction of its source run. -/
theorem sum_corrections_eq_runCorrection (m : ℕ) (r : Fin 9) (t : ℝ)
    (ht : t ∈ runInterval m r) :
    (∑ b : Fin 4, correction m (boxLabel b) (boxParameter m b t)) =
      runCorrection m t r := by
  rw [sum_corrections_on_run m r t ht]
  fin_cases r <;>
    simp [runCorrection, activeRunBox, Fin.sum_univ_succ, boxLabel, boxParameter_eq_vector]

/-- The global literal raw curve is the actual run map on every actual closed run interval. -/
theorem rawCurve_eq_runPoint (m : ℕ) (r : Fin 9) (t : ℝ)
    (ht : t ∈ runInterval m r) : rawCurve m t = runPoint m r t := by
  unfold rawCurve runPoint
  rw [baseline_eq_runAffine m r t ht, sum_corrections_eq_runCorrection m r t ht]

/-- All four corrections vanish on a corner and the global curve is its actual rounding map. -/
theorem rawCurve_eq_cornerCurve (m : ℕ) (i : Fin 8) (t : ℝ)
    (ht : t ∈ cornerInterval m i) : rawCurve m t = cornerCurve m i t := by
  unfold rawCurve cornerCurve
  rw [baseline_eq_corner m i t ht]
  simp only [correction_on_corner_zero m i _ t ht, Finset.sum_const_zero, add_zero]

theorem rawCurve_eqOn_runPoint (m : ℕ) (r : Fin 9) :
    EqOn (rawCurve m) (runPoint m r) (runInterval m r) :=
  fun t ht => rawCurve_eq_runPoint m r t ht

theorem rawCurve_eqOn_cornerCurve (m : ℕ) (i : Fin 8) :
    EqOn (rawCurve m) (cornerCurve m i) (cornerInterval m i) :=
  fun t ht => rawCurve_eq_cornerCurve m i t ht
end KnotHolonomy.Family.DoubleTwistPieceEvaluations





