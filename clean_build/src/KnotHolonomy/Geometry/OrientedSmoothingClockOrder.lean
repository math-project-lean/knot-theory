import KnotHolonomy.Geometry.OrientedCrossingSmoothing
import KnotHolonomy.Family.DoubleTwistSeifertPermutation
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Actual oriented cap portal-clock order

Actual inverse derivatives and a proved mean-value comparison locate every
old-strand cap collar before or after its own genuine crossing source clock.
The selected cap for an incoming dart reconnects to its actual paired outgoing
dart, linking the literal local geometry with the frozen source permutation.
No global Seifert Circle, surface or genus is assumed.
-/

noncomputable section
open Set Function Filter Topology
open scoped Manifold ContDiff
set_option maxHeartbeats 900000

namespace KnotHolonomy.Geometry.OrientedSmoothingClockOrder
open KnotHolonomy.Family SmoothTwistBox DoubleTwistLayout DoubleTwistCurve
open DoubleTwistCrossingIndex DoubleTwistSeifertPermutation
open OrientedCrossingSmoothing

/-- The genuine cosine derivative at the indexed source root. -/
def cosineSlope (m : ℕ) (k : Fin (2 * m)) : ℝ := 2 * Real.pi * (2 * ((k.val % 2 : ℕ) : ℝ) - 1)

theorem cosineSlope_ne_zero (m : ℕ) (k : Fin (2 * m)) : cosineSlope m k ≠ 0 :=
  mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero) (parityFactor_ne_zero k.val)

@[simp] theorem actualInverse_zero (m : ℕ) (k : Fin (2 * m)) :
    actualInverse m k 0 = rootParameter m k := by simp [actualInverse, safeClamp]

theorem actualInverse_cosine_identity (m : ℕ) (k : Fin (2 * m)) (x : ℝ)
    (hx : |x| ≤ 4 * targetRadius m k) : cosineCoordinate m (actualInverse m k x) = x := by
  rw [cosineCoordinate_actualInverse, safeClamp_identity _ (targetRadius_pos m k) x hx]

/-- Actual derivative of the actual inverse, derived from actual function identity. -/
theorem actualInverse_derivative_product (m : ℕ) (k : Fin (2 * m)) (x : ℝ)
    (hx : |x| < 4 * targetRadius m k) :
    deriv (cosineCoordinate m) (actualInverse m k x) * deriv (actualInverse m k) x = 1 := by
  have hg := ((cosineCoordinate_smooth m).differentiable (by simp) (actualInverse m k x)).hasDerivAt
  have hf := ((actualInverse_smooth m k).differentiable (by simp) x).hasDerivAt
  have hd := hg.comp x hf
  have he : id =ᶠ[𝓝 x] (cosineCoordinate m ∘ actualInverse m k) := by
    filter_upwards [isOpen_Ioo.mem_nhds (abs_lt.mp hx)] with y hy
    exact (actualInverse_cosine_identity m k y (abs_lt.mpr hy).le).symm
  exact (hd.congr_of_eventuallyEq he).unique (hasDerivAt_id x)

/-- The actual inverse has the same signed derivative as the true cosine root slope. -/
theorem actualInverse_signed_deriv_pos (m : ℕ) (k : Fin (2 * m)) (x : ℝ)
    (hx : |x| < 4 * targetRadius m k) : 0 < cosineSlope m k * deriv (actualInverse m k) x := by
  have hp := actualInverse_derivative_product m k x hx
  have hc : 0 < cosineSlope m k * deriv (cosineCoordinate m) (actualInverse m k x) :=
    cosineChart_source_orientation m k _ (actualInverse_mem_source m k x)
  have hn : deriv (actualInverse m k) x ≠ 0 := by
    intro h
    rw [h, mul_zero] at hp
    norm_num at hp
  calc
    0 < (cosineSlope m k * deriv (cosineCoordinate m) (actualInverse m k x)) *
        (deriv (actualInverse m k) x) ^ 2 := mul_pos hc (sq_pos_of_ne_zero hn)
    _ = cosineSlope m k * deriv (actualInverse m k) x := by
      rw [show (cosineSlope m k * deriv (cosineCoordinate m) (actualInverse m k x)) *
          (deriv (actualInverse m k) x) ^ 2 =
        cosineSlope m k * deriv (actualInverse m k) x *
          (deriv (cosineCoordinate m) (actualInverse m k x) * deriv (actualInverse m k) x) by ring,
        hp, mul_one]

def normalizedInverse (m : ℕ) (k : Fin (2 * m)) (x : ℝ) : ℝ :=
  cosineSlope m k * actualInverse m k x

theorem normalizedInverse_smooth (m : ℕ) (k : Fin (2 * m)) : ContDiff ℝ ∞ (normalizedInverse m k) :=
  contDiff_const.mul (actualInverse_smooth m k)

theorem normalizedInverse_hasDerivAt (m : ℕ) (k : Fin (2 * m)) (x : ℝ) :
    HasDerivAt (normalizedInverse m k) (cosineSlope m k * deriv (actualInverse m k) x) x :=
  (((actualInverse_smooth m k).differentiable (by simp) x).hasDerivAt).const_mul _

theorem normalizedInverse_strictMonoOn (m : ℕ) (k : Fin (2 * m)) :
    StrictMonoOn (normalizedInverse m k) (Ioo (-(4 * targetRadius m k)) (4 * targetRadius m k)) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioo _ _) (normalizedInverse_smooth m k).continuous.continuousOn
  intro x hx
  have hi : x ∈ Ioo (-(4 * targetRadius m k)) (4 * targetRadius m k) := by
    simpa only [isOpen_Ioo.interior_eq] using hx
  rw [(normalizedInverse_hasDerivAt m k x).deriv]
  exact actualInverse_signed_deriv_pos m k x (abs_lt.mpr hi)

/-- The actual phase parameter is on the correct side of its actual root. -/
theorem actualInverse_sub_root_product_pos (m : ℕ) (k : Fin (2 * m)) (x : ℝ)
    (hx : |x| < 4 * targetRadius m k) (hx0 : x ≠ 0) :
    0 < cosineSlope m k * (actualInverse m k x - rootParameter m k) * x := by
  have h0 : (0 : ℝ) ∈ Ioo (-(4 * targetRadius m k)) (4 * targetRadius m k) := by
    constructor <;> linarith [targetRadius_pos m k]
  have hxx : x ∈ Ioo (-(4 * targetRadius m k)) (4 * targetRadius m k) := abs_lt.mp hx
  rcases lt_trichotomy x 0 with hn | he | hp
  · have h := normalizedInverse_strictMonoOn m k hxx h0 hn
    dsimp [normalizedInverse] at h
    rw [actualInverse_zero] at h
    have hd : cosineSlope m k * (actualInverse m k x - rootParameter m k) < 0 := by nlinarith
    exact mul_pos_of_neg_of_neg hd hn
  · exact (hx0 he).elim
  · have h := normalizedInverse_strictMonoOn m k h0 hxx hp
    dsimp [normalizedInverse] at h
    rw [actualInverse_zero] at h
    have hd : 0 < cosineSlope m k * (actualInverse m k x - rootParameter m k) := by nlinarith
    exact mul_pos hd hp

/-- Literal old source clock at a cap ray point. -/
def portalClock (m : ℕ) (q : CrossingIndex m) (i : Fin 2) (y : ℝ) : ℝ :=
  traversalClock m (physicalBoxTraversal q.1 (seamBranch i y))
    (actualInverse m q.2 (actualCapArgument m q i y))

theorem seamSourcePoint_portalClock (m : ℕ) (q : CrossingIndex m) (i : Fin 2) (y : ℝ) :
    seamSourcePoint m q i y = Circle.exp (2 * Real.pi / period m * portalClock m q i y) := rfl

theorem traversalClock_sub (m : ℕ) (b : Fin 4) (s t : ℝ) :
    traversalClock m b s - traversalClock m b t = boxOrientation b * (s - t) := by
  fin_cases b <;> norm_num [traversalClock, boxOrientation]

theorem portalClock_sub_root (m : ℕ) (q : CrossingIndex m) (i : Fin 2) (y : ℝ) :
    portalClock m q i y - sourceClock m q (seamBranch i y) =
      boxOrientation (physicalBoxTraversal q.1 (seamBranch i y)) *
        (actualInverse m q.2 (actualCapArgument m q i y) - rootParameter m q.2) :=
  traversalClock_sub m _ _ _

theorem actualCapArgument_strict_small (m : ℕ) (q : CrossingIndex m) (i : Fin 2) (y : ℝ)
    (hy : |y| < 2 * targetRadius m q.2) : |actualCapArgument m q i y| < 4 * targetRadius m q.2 := by
  rw [actualCapArgument_abs]
  have hR := targetRadius_pos m q.2
  have h := capGap_window_bound (targetRadius m q.2) (targetRadius m q.2 / 2) hR
    (by linarith) (by linarith) y hy
  linarith

theorem actualCapArgument_ne_zero (m : ℕ) (q : CrossingIndex m) (i : Fin 2) (y : ℝ) :
    actualCapArgument m q i y ≠ 0 := by
  intro h
  have ha := actualCapArgument_abs m q i y
  rw [h, abs_zero] at ha
  have hp := capGap_pos (targetRadius m q.2) (targetRadius m q.2 / 2)
    (by linarith [targetRadius_pos m q.2]) y
  linarith

private theorem branch_orientation_product (p i : Fin 2) :
    boxOrientation (physicalBoxTraversal p i) * (if p = 0 then (1 : ℝ) else -1) * strandSign i = 1 := by
  fin_cases p <;> fin_cases i <;> norm_num [boxOrientation, physicalBoxTraversal, strandSign]

/-- The literal portal clock points before/after the root in the true oriented cap direction. -/
theorem portalClock_direction_product_pos (m : ℕ) (q : CrossingIndex m) (i : Fin 2) (y : ℝ)
    (hy : |y| < 2 * targetRadius m q.2) (hout : targetRadius m q.2 ≤ |y|) :
    0 < (portalClock m q i y - sourceClock m q (seamBranch i y)) * capSourceDirection m q * y := by
  have hinv := actualInverse_sub_root_product_pos m q.2 (actualCapArgument m q i y)
    (actualCapArgument_strict_small m q i y hy) (actualCapArgument_ne_zero m q i y)
  have hyarg : y = strandSign (seamBranch i y) * actualCapArgument m q i y := by
    rw [actualCapArgument, capGap_outside _ _ (targetRadius_pos m q.2) y hout]
    simpa only [mul_assoc] using (seamBranch_sign i y).symm
  have he : (portalClock m q i y - sourceClock m q (seamBranch i y)) * capSourceDirection m q * y =
      cosineSlope m q.2 * (actualInverse m q.2 (actualCapArgument m q i y) - rootParameter m q.2) *
        actualCapArgument m q i y := by
    rw [portalClock_sub_root]
    change boxOrientation (physicalBoxTraversal q.1 (seamBranch i y)) *
      (actualInverse m q.2 (actualCapArgument m q i y) - rootParameter m q.2) *
      (cosineSlope m q.2 * (if q.1 = 0 then 1 else -1)) *
      y = _
    calc
      _ = boxOrientation (physicalBoxTraversal q.1 (seamBranch i y)) *
          (actualInverse m q.2 (actualCapArgument m q i y) - rootParameter m q.2) *
          (cosineSlope m q.2 * (if q.1 = 0 then 1 else -1)) *
          (strandSign (seamBranch i y) * actualCapArgument m q i y) := by
        exact congrArg (fun z : ℝ => boxOrientation (physicalBoxTraversal q.1 (seamBranch i y)) *
          (actualInverse m q.2 (actualCapArgument m q i y) - rootParameter m q.2) *
          (cosineSlope m q.2 * (if q.1 = 0 then 1 else -1)) * z) hyarg
      _ = cosineSlope m q.2 * (actualInverse m q.2 (actualCapArgument m q i y) - rootParameter m q.2) *
          actualCapArgument m q i y *
          (boxOrientation (physicalBoxTraversal q.1 (seamBranch i y)) *
            (if q.1 = 0 then 1 else -1) * strandSign (seamBranch i y)) := by ring
      _ = _ := by rw [branch_orientation_product, mul_one]
  rw [he]
  exact hinv

/-- Literal cap sheet selected by a prescribed incoming old branch. -/
def capForIncoming (m : ℕ) (q : CrossingIndex m) (j : Fin 2) : Fin 2 :=
  if 0 < capSourceDirection m q then Fin.rev j else j

theorem capForIncoming_before_branch (m : ℕ) (q : CrossingIndex m) (j : Fin 2) (t : ℝ)
    (ht : t < 0) : seamBranch (capForIncoming m q j) (capSourceDirection m q * t) = j := by
  by_cases hd : 0 < capSourceDirection m q
  · have hy : ¬0 ≤ capSourceDirection m q * t := not_le.mpr (mul_neg_of_pos_of_neg hd ht)
    simp [capForIncoming, hd, seamBranch, hy]
  · have hn : capSourceDirection m q < 0 := by
      have hne := capSourceDirection_ne_zero m q
      have hle := le_of_not_gt hd
      exact lt_of_le_of_ne hle hne
    have hy : 0 ≤ capSourceDirection m q * t := (mul_pos_of_neg_of_neg hn ht).le
    simp [capForIncoming, hd, seamBranch, hy]

theorem capForIncoming_after_branch (m : ℕ) (q : CrossingIndex m) (j : Fin 2) (t : ℝ)
    (ht : 0 < t) : seamBranch (capForIncoming m q j) (capSourceDirection m q * t) = Fin.rev j := by
  by_cases hd : 0 < capSourceDirection m q
  · have hy : 0 ≤ capSourceDirection m q * t := (mul_pos hd ht).le
    simp [capForIncoming, hd, seamBranch, hy]
  · have hn : capSourceDirection m q < 0 := by
      have hne := capSourceDirection_ne_zero m q
      have hle := le_of_not_gt hd
      exact lt_of_le_of_ne hle hne
    have hy : ¬0 ≤ capSourceDirection m q * t := not_le.mpr (mul_neg_of_neg_of_pos hn ht)
    simp [capForIncoming, hd, seamBranch, hy]

/-- Portal clock in the literal source-directed cap parameter. -/
def directedPortalClock (m : ℕ) (q : CrossingIndex m) (i : Fin 2) (t : ℝ) : ℝ :=
  portalClock m q i (capSourceDirection m q * t)

theorem directedPortalClock_sub_mul_pos (m : ℕ) (q : CrossingIndex m) (i : Fin 2) (t : ℝ)
    (ht : |capSourceDirection m q * t| < 2 * targetRadius m q.2)
    (hout : targetRadius m q.2 ≤ |capSourceDirection m q * t|) :
    0 < (directedPortalClock m q i t - sourceClock m q (seamBranch i (capSourceDirection m q * t))) * t := by
  have h := portalClock_direction_product_pos m q i (capSourceDirection m q * t) ht hout
  apply (mul_pos_iff_of_pos_right (sq_pos_of_ne_zero (capSourceDirection_ne_zero m q))).mp
  convert h using 1
  unfold directedPortalClock
  ring

/-- Negative directed cap time really precedes its actual old branch's root clock. -/
theorem directedPortalClock_lt_root (m : ℕ) (q : CrossingIndex m) (i : Fin 2) (t : ℝ)
    (ht : t < 0) (hwin : |capSourceDirection m q * t| < 2 * targetRadius m q.2)
    (hout : targetRadius m q.2 ≤ |capSourceDirection m q * t|) :
    directedPortalClock m q i t < sourceClock m q (seamBranch i (capSourceDirection m q * t)) := by
  have h := directedPortalClock_sub_mul_pos m q i t hwin hout
  by_contra hn
  have hd : 0 ≤ directedPortalClock m q i t - sourceClock m q (seamBranch i (capSourceDirection m q * t)) := by
    linarith
  have hp := mul_nonpos_of_nonneg_of_nonpos hd ht.le
  linarith

/-- Positive directed cap time really follows its actual paired old branch's root clock. -/
theorem root_lt_directedPortalClock (m : ℕ) (q : CrossingIndex m) (i : Fin 2) (t : ℝ)
    (ht : 0 < t) (hwin : |capSourceDirection m q * t| < 2 * targetRadius m q.2)
    (hout : targetRadius m q.2 ≤ |capSourceDirection m q * t|) :
    sourceClock m q (seamBranch i (capSourceDirection m q * t)) < directedPortalClock m q i t := by
  have h := directedPortalClock_sub_mul_pos m q i t hwin hout
  by_contra hn
  have hd : directedPortalClock m q i t - sourceClock m q (seamBranch i (capSourceDirection m q * t)) ≤ 0 := by
    linarith
  have hp := mul_nonpos_of_nonpos_of_nonneg hd ht.le
  linarith

/-- Portal selected for an actual prescribed incoming branch. -/
def incomingPortalClock (m : ℕ) (q : CrossingIndex m) (j : Fin 2) (t : ℝ) : ℝ :=
  directedPortalClock m q (capForIncoming m q j) t

theorem incomingPortalClock_lt (m : ℕ) (q : CrossingIndex m) (j : Fin 2) (t : ℝ)
    (ht : t < 0) (hwin : |capSourceDirection m q * t| < 2 * targetRadius m q.2)
    (hout : targetRadius m q.2 ≤ |capSourceDirection m q * t|) :
    incomingPortalClock m q j t < sourceClock m q j := by
  simpa only [incomingPortalClock, capForIncoming_before_branch m q j t ht] using
    directedPortalClock_lt_root m q (capForIncoming m q j) t ht hwin hout

theorem incomingPortalClock_after (m : ℕ) (q : CrossingIndex m) (j : Fin 2) (t : ℝ)
    (ht : 0 < t) (hwin : |capSourceDirection m q * t| < 2 * targetRadius m q.2)
    (hout : targetRadius m q.2 ≤ |capSourceDirection m q * t|) :
    sourceClock m q (Fin.rev j) < incomingPortalClock m q j t := by
  simpa only [incomingPortalClock, capForIncoming_after_branch m q j t ht] using
    root_lt_directedPortalClock m q (capForIncoming m q j) t ht hwin hout

/-- Literal geometric cap outgoing branch is the actual paired crossing dart. -/
theorem actualCap_outgoing_dart (m : ℕ) (d : CrossingDart m) (t : ℝ) (ht : 0 < t) :
    (d.1, seamBranch (capForIncoming m d.1 d.2) (capSourceDirection m d.1 * t)) = crossingSwap m d := by
  rw [capForIncoming_after_branch m d.1 d.2 t ht]
  rfl

/-- Advancing the actual source then following the literal cap gives the actual reconnect. -/
theorem actualSeifertSuccessor_cap_outgoing (m : ℕ) (d : CrossingDart m) (t : ℝ) (ht : 0 < t) :
    ((sourceSuccessor m d).1,
      seamBranch (capForIncoming m (sourceSuccessor m d).1 (sourceSuccessor m d).2)
        (capSourceDirection m (sourceSuccessor m d).1 * t)) = seifertSuccessor m d := by
  rw [capForIncoming_after_branch m (sourceSuccessor m d).1 (sourceSuccessor m d).2 t ht]
  rfl

/-- Actual portal clocks stay strictly within a quarter clock-unit of their own root. -/
theorem portalClock_close_root (m : ℕ) (q : CrossingIndex m) (i : Fin 2) (y : ℝ) :
    |portalClock m q i y - sourceClock m q (seamBranch i y)| < 1 / 4 := by
  rw [portalClock_sub_root, abs_mul]
  have ho : |boxOrientation (physicalBoxTraversal q.1 (seamBranch i y))| = 1 := by
    generalize physicalBoxTraversal q.1 (seamBranch i y) = b
    fin_cases b <;> norm_num [boxOrientation]
  rw [ho, one_mul]
  have hx := cosineChart_source_range m q.2 (actualInverse_mem_source m q.2 (actualCapArgument m q i y))
  apply abs_lt.mpr
  constructor <;> linarith [hx.1, hx.2]

theorem portalClock_mem_Ico (m : ℕ) (q : CrossingIndex m) (i : Fin 2) (y : ℝ) :
    portalClock m q i y ∈ Ico 0 (period m) := by
  apply DoubleTwistEmbedding.box_source_mem_Ico m (physicalBoxTraversal q.1 (seamBranch i y))
  exact traversalClock_mem_box m _ _ (actualInverse_box_bounds m q.2 _)

/-- Fixed nonzero cap endpoints strictly inside the full old-strand collars. -/
def portalTime (m : ℕ) (q : CrossingIndex m) : ℝ :=
  3 * targetRadius m q.2 / (2 * |capSourceDirection m q|)

theorem portalTime_pos (m : ℕ) (q : CrossingIndex m) : 0 < portalTime m q := by
  unfold portalTime
  have hR := targetRadius_pos m q.2
  have hD := abs_pos.mpr (capSourceDirection_ne_zero m q)
  positivity

theorem portalTime_scaled_abs (m : ℕ) (q : CrossingIndex m) :
    |capSourceDirection m q * portalTime m q| = 3 * targetRadius m q.2 / 2 := by
  rw [abs_mul, abs_of_pos (portalTime_pos m q), portalTime]
  have hD := abs_pos.mpr (capSourceDirection_ne_zero m q)
  field_simp

theorem portalTime_window (m : ℕ) (q : CrossingIndex m) :
    |capSourceDirection m q * portalTime m q| < 2 * targetRadius m q.2 := by
  rw [portalTime_scaled_abs]
  linarith [targetRadius_pos m q.2]

theorem portalTime_collar (m : ℕ) (q : CrossingIndex m) :
    targetRadius m q.2 ≤ |capSourceDirection m q * portalTime m q| := by
  rw [portalTime_scaled_abs]
  linarith [targetRadius_pos m q.2]

theorem neg_portalTime_window (m : ℕ) (q : CrossingIndex m) :
    |capSourceDirection m q * (-portalTime m q)| < 2 * targetRadius m q.2 := by
  simpa only [mul_neg, abs_neg] using portalTime_window m q

theorem neg_portalTime_collar (m : ℕ) (q : CrossingIndex m) :
    targetRadius m q.2 ≤ |capSourceDirection m q * (-portalTime m q)| := by
  simpa only [mul_neg, abs_neg] using portalTime_collar m q

/-- Literal cut immediately before each actual crossing branch. -/
def beforeClock (m : ℕ) (q : CrossingIndex m) (j : Fin 2) : ℝ :=
  incomingPortalClock m q j (-portalTime m q)

/-- Literal cut immediately after that same actual branch, through its paired incoming cap. -/
def afterClock (m : ℕ) (q : CrossingIndex m) (j : Fin 2) : ℝ :=
  incomingPortalClock m q (Fin.rev j) (portalTime m q)

theorem beforeClock_lt_root (m : ℕ) (q : CrossingIndex m) (j : Fin 2) :
    beforeClock m q j < sourceClock m q j :=
  incomingPortalClock_lt m q j _ (neg_neg_of_pos (portalTime_pos m q))
    (neg_portalTime_window m q) (neg_portalTime_collar m q)

theorem root_lt_afterClock (m : ℕ) (q : CrossingIndex m) (j : Fin 2) :
    sourceClock m q j < afterClock m q j := by
  simpa [afterClock] using incomingPortalClock_after m q (Fin.rev j) _ (portalTime_pos m q)
    (portalTime_window m q) (portalTime_collar m q)

theorem beforeClock_close_root (m : ℕ) (q : CrossingIndex m) (j : Fin 2) :
    |beforeClock m q j - sourceClock m q j| < 1 / 4 := by
  simpa only [beforeClock, incomingPortalClock, directedPortalClock,
    capForIncoming_before_branch m q j _ (neg_neg_of_pos (portalTime_pos m q))] using
    portalClock_close_root m q (capForIncoming m q j) (capSourceDirection m q * (-portalTime m q))

theorem afterClock_close_root (m : ℕ) (q : CrossingIndex m) (j : Fin 2) :
    |afterClock m q j - sourceClock m q j| < 1 / 4 := by
  simpa [afterClock, incomingPortalClock, directedPortalClock,
    capForIncoming_after_branch m q (Fin.rev j) _ (portalTime_pos m q)] using
    portalClock_close_root m q (capForIncoming m q (Fin.rev j)) (capSourceDirection m q * portalTime m q)

theorem beforeClock_bounds (m : ℕ) (q : CrossingIndex m) (j : Fin 2) :
    beforeClock m q j ∈ Ioo (sourceClock m q j - 1 / 4) (sourceClock m q j) := by
  constructor
  · have h := (abs_lt.mp (beforeClock_close_root m q j)).1
    linarith
  · exact beforeClock_lt_root m q j

theorem afterClock_bounds (m : ℕ) (q : CrossingIndex m) (j : Fin 2) :
    afterClock m q j ∈ Ioo (sourceClock m q j) (sourceClock m q j + 1 / 4) := by
  constructor
  · exact root_lt_afterClock m q j
  · have h := (abs_lt.mp (afterClock_close_root m q j)).2
    linarith

end KnotHolonomy.Geometry.OrientedSmoothingClockOrder