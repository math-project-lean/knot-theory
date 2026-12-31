import KnotHolonomy.Family.DoubleTwistPieceData
import KnotHolonomy.Family.DoubleTwistRegions
import KnotHolonomy.Family.DoubleTwistIntervals

/-!
# Actual separation of the double-twist run and corner pieces

The inputs are actual source-interval memberships and equality of explicit
piece points. No desired injectivity or embedding certificate is an input.
-/

noncomputable section
open Set Function
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
namespace KnotHolonomy.Family.DoubleTwistPieceSeparation
open SmoothTwistBox SmoothRoundedCorner DoubleTwistLayout DoubleTwistCurve
open DoubleTwistPieceData DoubleTwistRegions DoubleTwistIntervals

private theorem k_correction_zero_outside (m : ℕ) (i : Fin 2) (x : ℝ)
    (hx : x ≤ 0 ∨ 2 * width m + 4 ≤ x) : correction m i (x - 1) = 0 := by
  apply correction_zero_collar
  rcases hx with hx | hx
  · left
    linarith
  · right
    dsimp [width] at hx
    linarith [Nat.cast_nonneg (α := ℝ) m]

private theorem l_correction_zero_outside (m : ℕ) (i : Fin 2) (x : ℝ)
    (hx : x ≤ 0 ∨ 2 * width m + 4 ≤ x) :
    correction m i (x - (width m + 5)) = 0 := by
  apply correction_zero_collar
  rcases hx with hx | hx
  · left
    linarith [width_ge_two m]
  · right
    dsimp [width] at hx ⊢
    linarith

/-- Twisting preserves the actual axial coordinate of every literal run. -/
theorem runPoint_axial (m : ℕ) (r : Fin 9) (t : ℝ) :
    runPoint m r t 0 = runAffine m r t 0 := by
  fin_cases r <;> simp [runPoint, runCorrection, correction_axial]

/-- Every reserved actual corner cube lies outside both twist supports in x. -/
theorem cornerCube_axial_outside (m : ℕ) (i : Fin 8) (p : SmoothTwistBox.Space)
    (hp : p ∈ cornerCube m i) : p 0 ≤ 0 ∨ 2 * width m + 4 ≤ p 0 := by
  have hx := (mem_cornerCube_iff m i p).mp hp 0
  have hA := width_ge_two m
  fin_cases i <;> norm_num [cornerPoint, radius] at hx
  all_goals first | (left; linarith) | (right; linarith)

/-- Outside the actual twist supports all actual run corrections vanish. -/
theorem runPoint_eq_affine_of_axial_outside (m : ℕ) (r : Fin 9) (t : ℝ)
    (hx : runPoint m r t 0 ≤ 0 ∨ 2 * width m + 4 ≤ runPoint m r t 0) :
    runPoint m r t = runAffine m r t := by
  rw [runPoint_axial] at hx
  have hk := k_correction_zero_outside m 1 (runAffine m r t 0) hx
  have hk0 := k_correction_zero_outside m 0 (runAffine m r t 0) hx
  have hl := l_correction_zero_outside m 0 (runAffine m r t 0) hx
  have hl1 := l_correction_zero_outside m 1 (runAffine m r t 0) hx
  fin_cases r <;> simp [runAffine] at hk hk0 hl hl1
  all_goals simp [runPoint, runCorrection]
  all_goals try simp only [add_zero]
  all_goals first
    | simpa only [hk0, add_zero]
    | (have hL : correction m 0 (3 * width m + 9 - t) = 0 := by
         convert hl using 2 <;> ring
       have hK : correction m 1 (4 * width m + 13 - t) = 0 := by
         convert hk using 2 <;> ring
       simp only [hL, hK, add_zero])
    | (have hL : correction m 1 (t - 5 * width m - 25) = 0 := by
         convert hl1 using 2 <;> ring
       simp only [hL, add_zero])

/-- A run meeting a corner cube has its actual affine formula there. -/
theorem runPoint_eq_affine_of_mem_cornerCube (m : ℕ) (r : Fin 9) (i : Fin 8) (t : ℝ)
    (h : runPoint m r t ∈ cornerCube m i) : runPoint m r t = runAffine m r t :=
  runPoint_eq_affine_of_axial_outside m r t (cornerCube_axial_outside m i _ h)



private theorem k_correction_zero_right_mid (m : ℕ) (i : Fin 2) (x : ℝ)
    (hx : width m + 2 < x) : correction m i (x - 1) = 0 := by
  apply correction_zero_collar
  right
  dsimp [width] at hx
  linarith

private theorem l_correction_zero_left_mid (m : ℕ) (i : Fin 2) (x : ℝ)
    (hx : x ≤ width m + 2) : correction m i (x - (width m + 5)) = 0 := by
  apply correction_zero_collar
  left
  linarith

/-- The actual first horizontal run is the translated upper K strand. -/
theorem runPoint_zero_strand (m : ℕ) (t : ℝ) :
    runPoint m 0 t = ![1, 0, 0] + strand (fullPhase m) 0 (t - 1) := by
  ext a
  fin_cases a <;> simp [runPoint, runCorrection, runAffine, correction, straight, strand,
    strandSign] <;> ring

/-- The actual third horizontal run is the translated lower L strand. -/
theorem runPoint_four_strand (m : ℕ) (t : ℝ) :
    runPoint m 4 t = ![width m + 5, -2, 0] +
      strand (fullPhase m) 1 (t - 5 * width m - 25) := by
  ext a
  fin_cases a <;> simp [runPoint, runCorrection, runAffine, correction, straight, strand,
    strandSign] <;> ring

/-- On the left side of the actual gap, the middle run is the lower K strand. -/
theorem runPoint_two_k_strand (m : ℕ) (t : ℝ)
    (hx : runPoint m 2 t 0 ≤ width m + 2) :
    runPoint m 2 t = ![1, 0, 0] + strand (fullPhase m) 1 (4 * width m + 13 - t) := by
  rw [runPoint_axial] at hx
  simp [runAffine] at hx
  have hh := l_correction_zero_left_mid m 0 (4 * width m + 14 - t) (by linarith)
  have hL : correction m 0 (3 * width m + 9 - t) = 0 := by
    convert hh using 2 <;> ring
  simp only [runPoint, runCorrection] at ⊢
  simp only [hL, add_zero, zero_add]
  ext a
  fin_cases a <;> simp [runAffine, correction, straight, strand, strandSign] <;> ring

/-- On the right side of the actual gap, the middle run is the upper L strand. -/
theorem runPoint_two_l_strand (m : ℕ) (t : ℝ)
    (hx : width m + 2 < runPoint m 2 t 0) :
    runPoint m 2 t = ![width m + 5, -2, 0] +
      strand (fullPhase m) 0 (3 * width m + 9 - t) := by
  rw [runPoint_axial] at hx
  simp [runAffine] at hx
  have hh := k_correction_zero_right_mid m 1 (4 * width m + 14 - t) hx
  have hK : correction m 1 (4 * width m + 13 - t) = 0 := by
    convert hh using 2 <;> ring
  simp only [runPoint, runCorrection] at ⊢
  simp only [hK, add_zero, zero_add]
  ext a
  fin_cases a <;> simp [runAffine, correction, straight, strand, strandSign] <;> ring

private theorem runPoint_zero_straight_right_mid (m : ℕ) (t : ℝ)
    (hx : width m + 2 < runPoint m 0 t 0) : runPoint m 0 t = runAffine m 0 t := by
  rw [runPoint_axial] at hx
  simp [runAffine] at hx
  have hK := k_correction_zero_right_mid m 0 t hx
  simp [runPoint, runCorrection, hK]

private theorem runPoint_four_straight_left_mid (m : ℕ) (t : ℝ)
    (hx : runPoint m 4 t 0 ≤ width m + 2) : runPoint m 4 t = runAffine m 4 t := by
  rw [runPoint_axial] at hx
  simp [runAffine] at hx
  have hh := l_correction_zero_left_mid m 1 (t - 4 * width m - 20) (by linarith)
  have hL : correction m 1 (t - 5 * width m - 25) = 0 := by
    convert hh using 2 <;> ring
  simp [runPoint, runCorrection, hL]

theorem runPoint_zero_ybounds (m : ℕ) (t : ℝ) :
    -1 ≤ runPoint m 0 t 1 ∧ runPoint m 0 t 1 ≤ 1 := by
  have hy := congrFun (runPoint_zero_strand m t) 1
  simp [strand, strandSign] at hy
  have h₁ := Real.neg_one_le_cos (fullPhase m (t - 1))
  have h₂ := Real.cos_le_one (fullPhase m (t - 1))
  constructor <;> linarith

theorem runPoint_four_ybounds (m : ℕ) (t : ℝ) :
    -3 ≤ runPoint m 4 t 1 ∧ runPoint m 4 t 1 ≤ -1 := by
  have hy := congrFun (runPoint_four_strand m t) 1
  simp [strand, strandSign] at hy
  have h₁ := Real.neg_one_le_cos (fullPhase m (t - 5 * width m - 25))
  have h₂ := Real.cos_le_one (fullPhase m (t - 5 * width m - 25))
  constructor <;> linarith

private theorem runPoint_two_k_ybounds (m : ℕ) (t : ℝ)
    (hx : runPoint m 2 t 0 ≤ width m + 2) :
    -1 ≤ runPoint m 2 t 1 ∧ runPoint m 2 t 1 ≤ 1 := by
  have hy := congrFun (runPoint_two_k_strand m t hx) 1
  simp [strand, strandSign] at hy
  have h₁ := Real.neg_one_le_cos (fullPhase m (4 * width m + 13 - t))
  have h₂ := Real.cos_le_one (fullPhase m (4 * width m + 13 - t))
  constructor <;> linarith

private theorem runPoint_two_l_ybounds (m : ℕ) (t : ℝ)
    (hx : width m + 2 < runPoint m 2 t 0) :
    -3 ≤ runPoint m 2 t 1 ∧ runPoint m 2 t 1 ≤ -1 := by
  have hy := congrFun (runPoint_two_l_strand m t hx) 1
  simp [strand, strandSign] at hy
  have h₁ := Real.neg_one_le_cos (fullPhase m (3 * width m + 9 - t))
  have h₂ := Real.cos_le_one (fullPhase m (3 * width m + 9 - t))
  constructor <;> linarith

/-- Actual broad transverse bounds of the double-box middle run. -/
theorem runPoint_two_ybounds (m : ℕ) (t : ℝ) :
    -3 ≤ runPoint m 2 t 1 ∧ runPoint m 2 t 1 ≤ 1 := by
  by_cases hx : runPoint m 2 t 0 ≤ width m + 2
  · have hy := runPoint_two_k_ybounds m t hx
    constructor <;> linarith [hy.1, hy.2]
  · have hy := runPoint_two_l_ybounds m t (lt_of_not_ge hx)
    constructor <;> linarith [hy.1, hy.2]

/-- The two actual K/L runs never collide; the K case uses whole-strand injection. -/
theorem runPoint_zero_ne_two (m : ℕ) (t u : ℝ) : runPoint m 0 t ≠ runPoint m 2 u := by
  intro heq
  by_cases hx : runPoint m 2 u 0 ≤ width m + 2
  · have hh := heq
    rw [runPoint_zero_strand, runPoint_two_k_strand m u hx] at hh
    have hp : ((0 : Fin 2), t - 1) = ((1 : Fin 2), 4 * width m + 13 - u) :=
      strand_union_injective (fullPhase m) (add_left_cancel hh)
    have hi := congrArg Prod.fst hp
    norm_num at hi
  · have hx' : width m + 2 < runPoint m 0 t 0 := by
      rw [heq]
      exact lt_of_not_ge hx
    have hstraight := runPoint_zero_straight_right_mid m t hx'
    have hy0 : runPoint m 0 t 1 = 1 := by rw [hstraight]; simp [runAffine]
    have hy2 := (runPoint_two_l_ybounds m u (lt_of_not_ge hx)).2
    have hy := congrFun heq 1
    linarith

/-- The two actual L/K runs never collide; the L case uses whole-strand injection. -/
theorem runPoint_two_ne_four (m : ℕ) (t u : ℝ) : runPoint m 2 t ≠ runPoint m 4 u := by
  intro heq
  by_cases hx : runPoint m 2 t 0 ≤ width m + 2
  · have hx' : runPoint m 4 u 0 ≤ width m + 2 := by rw [← heq]; exact hx
    have hstraight := runPoint_four_straight_left_mid m u hx'
    have hy4 : runPoint m 4 u 1 = -3 := by rw [hstraight]; simp [runAffine]
    have hy2 := (runPoint_two_k_ybounds m t hx).1
    have hy := congrFun heq 1
    linarith
  · have hh := heq
    rw [runPoint_two_l_strand m t (lt_of_not_ge hx), runPoint_four_strand] at hh
    have hp : ((0 : Fin 2), 3 * width m + 9 - t) = ((1 : Fin 2), u - 5 * width m - 25) :=
      strand_union_injective (fullPhase m) (add_left_cancel hh)
    have hi := congrArg Prod.fst hp
    norm_num at hi

/-- The actual upper and lower outer horizontal runs never collide. -/
theorem runPoint_zero_ne_four (m : ℕ) (t u : ℝ) : runPoint m 0 t ≠ runPoint m 4 u := by
  intro heq
  by_cases hx : runPoint m 0 t 0 ≤ width m + 2
  · have hx' : runPoint m 4 u 0 ≤ width m + 2 := by rw [← heq]; exact hx
    have hstraight := runPoint_four_straight_left_mid m u hx'
    have hy4 : runPoint m 4 u 1 = -3 := by rw [hstraight]; simp [runAffine]
    have hy0 := (runPoint_zero_ybounds m t).1
    have hy := congrFun heq 1
    linarith
  · have hstraight := runPoint_zero_straight_right_mid m t (lt_of_not_ge hx)
    have hy0 : runPoint m 0 t 1 = 1 := by rw [hstraight]; simp [runAffine]
    have hy4 := (runPoint_four_ybounds m u).2
    have hy := congrFun heq 1
    linarith




/-- Exact literal bounds for the actual transverse coordinate of every run. -/
theorem runPoint_ybounds (m : ℕ) (r : Fin 9) (t : ℝ) :
    ![-1, 2 * width m + 7 - t, -3, 4 * width m + 15 - t, -3,
      t - 6 * width m - 30, 4, 8 * width m + 48 - t, 1] r ≤ runPoint m r t 1 ∧
    runPoint m r t 1 ≤ ![1, 2 * width m + 7 - t, 1, 4 * width m + 15 - t, -1,
      t - 6 * width m - 30, 4, 8 * width m + 48 - t, 1] r := by
  fin_cases r
  all_goals first
    | exact runPoint_zero_ybounds m t
    | exact runPoint_two_ybounds m t
    | exact runPoint_four_ybounds m t
    | simp [runPoint, runCorrection, runAffine]

private theorem runPoint_two_ne_eight (m : ℕ) (t u : ℝ)
    (huS : u ∈ Ico 0 (period m)) : runPoint m 2 t ≠ runPoint m 8 u := by
  intro heq
  have hx : runPoint m 2 t 0 ≤ 0 := by
    rw [heq, runPoint_axial]
    simp [runAffine]
    linarith [huS.2]
  have ha := runPoint_eq_affine_of_axial_outside m 2 t (Or.inl hx)
  have hy := congrFun heq 1
  rw [ha] at hy
  simp [runAffine, runPoint, runCorrection] at hy
  linarith

/-- Equality of actual run points in the fundamental source interval forces
one and the same global clock. The final `S` endpoint is excluded by `Ico`. -/
theorem run_run_equal_clock (m : ℕ) (r s : Fin 9) (t u : ℝ)
    (ht : t ∈ runInterval m r) (hu : u ∈ runInterval m s)
    (htS : t ∈ Ico 0 (period m)) (huS : u ∈ Ico 0 (period m))
    (heq : runPoint m r t = runPoint m s u) : t = u := by
  have hrs : r = s := by
    by_contra hne
    have hx := congrFun heq 0
    rw [runPoint_axial, runPoint_axial] at hx
    have hy := congrFun heq 1
    have hyt := runPoint_ybounds m r t
    have hyu := runPoint_ybounds m s u
    have hA := width_ge_two m
    fin_cases r <;> fin_cases s
    all_goals first
      | exact hne rfl
      | exact runPoint_zero_ne_two m t u heq
      | exact runPoint_zero_ne_two m u t heq.symm
      | exact runPoint_two_ne_four m t u heq
      | exact runPoint_two_ne_four m u t heq.symm
      | exact runPoint_zero_ne_four m t u heq
      | exact runPoint_zero_ne_four m u t heq.symm
      | exact runPoint_two_ne_eight m t u huS heq
      | exact runPoint_two_ne_eight m u t htS heq.symm
      | (norm_num [runAffine, period] at hx <;>
          norm_num [runAffine] at hy <;>
          norm_num at hyt <;>
          norm_num at hyu <;>
          norm_num [runInterval, runStart, runEnd, cornerStart, cornerEnd, cornerTime, radius, period] at ht <;>
          norm_num [runInterval, runStart, runEnd, cornerStart, cornerEnd, cornerTime, radius, period] at hu <;>
          norm_num [period] at htS <;>
          norm_num [period] at huS <;>
          linarith)
  subst s
  exact runPoint_injective m r heq

/-- Actual rounded corners cannot collide at different source clocks. -/
theorem corner_corner_equal_clock (m : ℕ) (i j : Fin 8) (t u : ℝ)
    (ht : t ∈ cornerInterval m i) (hu : u ∈ cornerInterval m j)
    (heq : cornerCurve m i t = cornerCurve m j u) : t = u := by
  by_cases hij : i = j
  · subst j
    exact cornerCurve_injective m i heq
  · have hd := pairwise_cornerCube_disjoint m hij
    have hi := cornerCurve_mem_cornerCube m i t ht
    have hj : cornerCurve m i t ∈ cornerCube m j := by
      rw [heq]
      exact cornerCurve_mem_cornerCube m j u hu
    exact False.elim (Set.disjoint_left.mp hd hi hj)

private theorem runAffine_incoming_corner (m : ℕ) (i : Fin 8) (t : ℝ) :
    runAffine m i.castSucc t = cornerPoint m i +
      (t - cornerTime m i) • runVelocity i.castSucc := by
  fin_cases i <;> ext a <;> fin_cases a <;>
    simp [runAffine, cornerPoint, cornerTime, runVelocity, period] <;> ring

private theorem runAffine_outgoing_corner (m : ℕ) (i : Fin 8) (t : ℝ) :
    runAffine m i.succ t = cornerPoint m i +
      (t - cornerTime m i) • runVelocity i.succ := by
  fin_cases i <;> ext a <;> fin_cases a <;>
    simp [runAffine, cornerPoint, cornerTime, runVelocity, period] <;> ring

private theorem cornerClock_incoming (i : Fin 8) :
    DoubleTwistPieceData.cornerClock i (runVelocity i.castSucc) = 1 := by
  have hh := cornerClock_directionMap (cornerDirections_independent i) ![1, 0]
  simpa [DoubleTwistPieceData.cornerClock, directionMap_apply] using hh

private theorem cornerClock_outgoing (i : Fin 8) :
    DoubleTwistPieceData.cornerClock i (runVelocity i.succ) = 1 := by
  have hh := cornerClock_directionMap (cornerDirections_independent i) ![0, 1]
  simpa [DoubleTwistPieceData.cornerClock, directionMap_apply] using hh

/-- A literal affine run can meet a reserved corner cube only when the run is
one of that actual corner's two adjacent runs. -/
theorem runAffine_mem_cornerCube_adjacent (m : ℕ) (r : Fin 9) (i : Fin 8) (t : ℝ)
    (ht : t ∈ runInterval m r) (hp : runAffine m r t ∈ cornerCube m i) :
    r = i.castSucc ∨ r = i.succ := by
  have hx := (mem_cornerCube_iff m i _).mp hp 0
  have hy := (mem_cornerCube_iff m i _).mp hp 1
  have hA := width_ge_two m
  fin_cases r <;> fin_cases i <;>
    norm_num [runAffine, cornerPoint, runInterval, runStart, runEnd,
      cornerStart, cornerEnd, cornerTime, radius, period] at * <;> linarith

/-- A run/corner point equality at a join recovers exactly the shared global
clock. No endpoint is discarded and no separation conclusion is assumed. -/
theorem run_corner_equal_clock (m : ℕ) (r : Fin 9) (i : Fin 8) (t u : ℝ)
    (ht : t ∈ runInterval m r) (hu : u ∈ cornerInterval m i)
    (heq : runPoint m r t = cornerCurve m i u) : t = u := by
  have hp : runPoint m r t ∈ cornerCube m i := by
    rw [heq]
    exact cornerCurve_mem_cornerCube m i u hu
  have ha := runPoint_eq_affine_of_mem_cornerCube m r i t hp
  have hp' : runAffine m r t ∈ cornerCube m i := by rwa [← ha]
  have heq' : runAffine m r t = cornerCurve m i u := ha.symm.trans heq
  rcases runAffine_mem_cornerCube_adjacent m r i t ht hp' with hr | hr
  · subst r
    have hclock : DoubleTwistPieceData.cornerClock i
        (runAffine m i.castSucc t - cornerPoint m i) = t - cornerTime m i := by
      rw [runAffine_incoming_corner]
      simp only [add_sub_cancel_left, map_smul, cornerClock_incoming, smul_eq_mul, mul_one]
    have hh := congrArg (fun p => DoubleTwistPieceData.cornerClock i (p - cornerPoint m i)) heq'
    rw [hclock, cornerCurve_clock_eq] at hh
    linarith
  · subst r
    have hclock : DoubleTwistPieceData.cornerClock i
        (runAffine m i.succ t - cornerPoint m i) = t - cornerTime m i := by
      rw [runAffine_outgoing_corner]
      simp only [add_sub_cancel_left, map_smul, cornerClock_outgoing, smul_eq_mul, mul_one]
    have hh := congrArg (fun p => DoubleTwistPieceData.cornerClock i (p - cornerPoint m i)) heq'
    rw [hclock, cornerCurve_clock_eq] at hh
    linarith

theorem corner_run_equal_clock (m : ℕ) (i : Fin 8) (r : Fin 9) (t u : ℝ)
    (ht : t ∈ cornerInterval m i) (hu : u ∈ runInterval m r)
    (heq : cornerCurve m i t = runPoint m r u) : t = u :=
  (run_corner_equal_clock m r i u t hu ht heq.symm).symm

end KnotHolonomy.Family.DoubleTwistPieceSeparation




