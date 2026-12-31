import KnotHolonomy.Family.DoubleTwistSeifertSourcePieces

/-!
# Actual smooth source changes at the literal Seifert piece seams

These source changes are constructed from the actual branch clock inverse and
actual positive old-arc lengths. They match literal cap and old-arc maps on
full open collars and have positive actual derivatives there. No arclength
seam, global Circle, filling disk or surface is assumed.
-/

noncomputable section
open Set Function Filter Topology
open scoped Manifold ContDiff
set_option maxHeartbeats 900000

namespace KnotHolonomy.Family.DoubleTwistSeifertSeams
open SmoothTwistBox DoubleTwistLayout DoubleTwistCurve DoubleTwistEmbedding
open DoubleTwistCrossingIndex DoubleTwistSeifertPermutation DoubleTwistSeifertSourcePieces
open KnotHolonomy.Geometry OrientedCrossingSmoothing OrientedSmoothingClockOrder
open KnotHolonomy.Unknotting.DiagramEquivalence

/-- Actual positive source-clock length of the surviving old piece. -/
def oldLength (m : ℕ) (d : CrossingDart m) : ℝ := oldClockEnd m d - oldClockStart m d

theorem oldLength_pos (m : ℕ) (d : CrossingDart m) : 0 < oldLength m d :=
  sub_pos.mpr (oldClock_start_lt_end m d)

/-- The actual incoming old arc at the negative cap end. -/
def leftOldDart (m : ℕ) (e : CrossingDart m) : CrossingDart m := (sourceSuccessor m).symm e

/-- The actual outgoing old arc at the positive cap end. -/
def rightOldDart (m : ℕ) (e : CrossingDart m) : CrossingDart m := crossingSwap m e

/-- Actual smooth old-arc parameter at the negative cap collar, with the true period lift. -/
def leftSeamParameter (m : ℕ) (e : CrossingDart m) (t : ℝ) : ℝ :=
  (strandPortalClock m e.1 e.2 t + wrapOffset m (leftOldDart m e) - oldClockStart m (leftOldDart m e)) /
    oldLength m (leftOldDart m e)

/-- Actual smooth old-arc parameter at the paired positive cap collar. -/
def rightSeamParameter (m : ℕ) (e : CrossingDart m) (t : ℝ) : ℝ :=
  (strandPortalClock m e.1 (Fin.rev e.2) t - oldClockStart m (rightOldDart m e)) /
    oldLength m (rightOldDart m e)

theorem leftSeamParameter_smooth (m : ℕ) (e : CrossingDart m) :
    ContDiff ℝ ∞ (leftSeamParameter m e) :=
  (((strandPortalClock_smooth m e.1 e.2).add contDiff_const).sub contDiff_const).div_const _

theorem rightSeamParameter_smooth (m : ℕ) (e : CrossingDart m) :
    ContDiff ℝ ∞ (rightSeamParameter m e) :=
  ((strandPortalClock_smooth m e.1 (Fin.rev e.2)).sub contDiff_const).div_const _

theorem leftSeamParameter_hasDerivAt (m : ℕ) (e : CrossingDart m) (t : ℝ) :
    HasDerivAt (leftSeamParameter m e)
      (deriv (strandPortalClock m e.1 e.2) t / oldLength m (leftOldDart m e)) t := by
  have hd := ((strandPortalClock_smooth m e.1 e.2).differentiable (by simp) t).hasDerivAt
  simpa only [leftSeamParameter] using! ((hd.add_const (wrapOffset m (leftOldDart m e))).sub_const
    (oldClockStart m (leftOldDart m e))).div_const (oldLength m (leftOldDart m e))

theorem rightSeamParameter_hasDerivAt (m : ℕ) (e : CrossingDart m) (t : ℝ) :
    HasDerivAt (rightSeamParameter m e)
      (deriv (strandPortalClock m e.1 (Fin.rev e.2)) t / oldLength m (rightOldDart m e)) t := by
  have hd := ((strandPortalClock_smooth m e.1 (Fin.rev e.2)).differentiable (by simp) t).hasDerivAt
  simpa only [rightSeamParameter] using! (hd.sub_const (oldClockStart m (rightOldDart m e))).div_const
    (oldLength m (rightOldDart m e))

/-- A true open neighborhood of the entire compact cap, not merely an endpoint assertion. -/
def seamWindow (m : ℕ) (e : CrossingDart m) : Set ℝ :=
  Ioo (-(2 * portalTime m e.1)) (2 * portalTime m e.1)

theorem seamWindow_scaled_bound (m : ℕ) (e : CrossingDart m) (t : ℝ) (ht : t ∈ seamWindow m e) :
    |capSourceDirection m e.1 * t| < 4 * targetRadius m e.1.2 := by
  have hD := abs_pos.mpr (capSourceDirection_ne_zero m e.1)
  have hm := mul_lt_mul_of_pos_left (abs_lt.mpr ht) hD
  have hT : |capSourceDirection m e.1| * portalTime m e.1 = 3 * targetRadius m e.1.2 / 2 := by
    simpa only [abs_mul, abs_of_pos (portalTime_pos m e.1)] using portalTime_scaled_abs m e.1
  rw [abs_mul]
  nlinarith [targetRadius_pos m e.1.2]

theorem leftSeamParameter_deriv_pos (m : ℕ) (e : CrossingDart m) (t : ℝ) (ht : t ∈ seamWindow m e) :
    0 < deriv (leftSeamParameter m e) t := by
  rw [(leftSeamParameter_hasDerivAt m e t).deriv]
  exact div_pos (strandPortalClock_deriv_pos m e.1 e.2 t (seamWindow_scaled_bound m e t ht))
    (oldLength_pos m _)

theorem rightSeamParameter_deriv_pos (m : ℕ) (e : CrossingDart m) (t : ℝ) (ht : t ∈ seamWindow m e) :
    0 < deriv (rightSeamParameter m e) t := by
  rw [(rightSeamParameter_hasDerivAt m e t).deriv]
  exact div_pos (strandPortalClock_deriv_pos m e.1 (Fin.rev e.2) t (seamWindow_scaled_bound m e t ht))
    (oldLength_pos m _)

/-- Exact global evaluation of the actual lifted left old-arc clock. -/
theorem leftSeamParameter_clock (m : ℕ) (e : CrossingDart m) (t : ℝ) :
    oldClock m (leftOldDart m e) (leftSeamParameter m e t) =
      strandPortalClock m e.1 e.2 t + wrapOffset m (leftOldDart m e) := by
  have hL := (oldLength_pos m (leftOldDart m e)).ne'
  unfold oldClock
  change oldClockStart m (leftOldDart m e) + oldLength m (leftOldDart m e) * _ = _
  unfold leftSeamParameter
  field_simp
  ring

/-- Exact global evaluation of the actual right old-arc clock. -/
theorem rightSeamParameter_clock (m : ℕ) (e : CrossingDart m) (t : ℝ) :
    oldClock m (rightOldDart m e) (rightSeamParameter m e t) =
      strandPortalClock m e.1 (Fin.rev e.2) t := by
  have hL := (oldLength_pos m (rightOldDart m e)).ne'
  unfold oldClock
  change oldClockStart m (rightOldDart m e) + oldLength m (rightOldDart m e) * _ = _
  unfold rightSeamParameter
  field_simp
  ring

theorem strandPortalClock_negative_end (m : ℕ) (e : CrossingDart m) :
    strandPortalClock m e.1 e.2 (-portalTime m e.1) = beforeClock m e.1 e.2 := by
  exact (incomingPortalClock_eq_strand_before m e.1 e.2 _
    (neg_neg_of_pos (portalTime_pos m e.1)) (neg_portalTime_collar m e.1)).symm

theorem strandPortalClock_positive_end (m : ℕ) (e : CrossingDart m) :
    strandPortalClock m e.1 (Fin.rev e.2) (portalTime m e.1) = afterClock m e.1 (Fin.rev e.2) := by
  simpa [afterClock] using (incomingPortalClock_eq_strand_after m e.1 e.2 _
    (portalTime_pos m e.1) (portalTime_collar m e.1)).symm

@[simp] theorem leftSeamParameter_endpoint (m : ℕ) (e : CrossingDart m) :
    leftSeamParameter m e (-portalTime m e.1) = 1 := by
  apply (oldClock_strictMono m (leftOldDart m e)).injective
  rw [leftSeamParameter_clock, strandPortalClock_negative_end, oldClock_one, oldClockEnd]
  simp [leftOldDart]

@[simp] theorem rightSeamParameter_endpoint (m : ℕ) (e : CrossingDart m) :
    rightSeamParameter m e (portalTime m e.1) = 0 := by
  apply (oldClock_strictMono m (rightOldDart m e)).injective
  rw [rightSeamParameter_clock, strandPortalClock_positive_end, oldClock_zero]
  rfl

/-- The global smooth left source change realizes the actual original clock. -/
theorem oldArc_leftSeamParameter (m : ℕ) (e : CrossingDart m) (t : ℝ) :
    oldArc m (leftOldDart m e) (leftSeamParameter m e t) = clockCurve m (strandPortalClock m e.1 e.2 t) := by
  change clockCurve m (oldClock m _ _) = _
  rw [leftSeamParameter_clock]
  exact clockCurve_add_wrapOffset m _ _

theorem oldArc_rightSeamParameter (m : ℕ) (e : CrossingDart m) (t : ℝ) :
    oldArc m (rightOldDart m e) (rightSeamParameter m e t) =
      clockCurve m (strandPortalClock m e.1 (Fin.rev e.2) t) := by
  change clockCurve m (oldClock m _ _) = _
  rw [rightSeamParameter_clock]

/-- Literal equality on the entire incoming original cap collar. -/
theorem capArc_eq_leftSeam_collar (m : ℕ) (e : CrossingDart m) (t : ℝ) (ht : t < 0)
    (hinner : targetRadius m e.1.2 ≤ |capSourceDirection m e.1 * t|)
    (houter : |capSourceDirection m e.1 * t| < 2 * targetRadius m e.1.2) :
    capArc m e t = oldArc m (leftOldDart m e) (leftSeamParameter m e t) := by
  rw [capArc_clock_collar m e t hinner houter, oldArc_leftSeamParameter,
    incomingPortalClock_eq_strand_before m e.1 e.2 t ht hinner]

/-- Literal equality on the entire paired outgoing original cap collar. -/
theorem capArc_eq_rightSeam_collar (m : ℕ) (e : CrossingDart m) (t : ℝ) (ht : 0 < t)
    (hinner : targetRadius m e.1.2 ≤ |capSourceDirection m e.1 * t|)
    (houter : |capSourceDirection m e.1 * t| < 2 * targetRadius m e.1.2) :
    capArc m e t = oldArc m (rightOldDart m e) (rightSeamParameter m e t) := by
  rw [capArc_clock_collar m e t hinner houter, oldArc_rightSeamParameter,
    incomingPortalClock_eq_strand_after m e.1 e.2 t ht hinner]

/-- Genuine open-neighborhood equality at the left actual seam. -/
theorem capArc_eventually_leftSeam (m : ℕ) (e : CrossingDart m) :
    capArc m e =ᶠ[𝓝 (-portalTime m e.1)]
      (oldArc m (leftOldDart m e) ∘ leftSeamParameter m e) := by
  filter_upwards [(capCollar_isOpen m e.1).mem_nhds (neg_portalTime_mem_capCollar m e.1),
    isOpen_Iio.mem_nhds (show -portalTime m e.1 < 0 by linarith [portalTime_pos m e.1])] with t hc ht
  exact capArc_eq_leftSeam_collar m e t ht hc.1.le hc.2

/-- Genuine open-neighborhood equality at the right actual seam. -/
theorem capArc_eventually_rightSeam (m : ℕ) (e : CrossingDart m) :
    capArc m e =ᶠ[𝓝 (portalTime m e.1)]
      (oldArc m (rightOldDart m e) ∘ rightSeamParameter m e) := by
  filter_upwards [(capCollar_isOpen m e.1).mem_nhds (portalTime_mem_capCollar m e.1),
    isOpen_Ioi.mem_nhds (show 0 < portalTime m e.1 from portalTime_pos m e.1)] with t hc ht
  exact capArc_eq_rightSeam_collar m e t ht hc.1.le hc.2

end KnotHolonomy.Family.DoubleTwistSeifertSeams
