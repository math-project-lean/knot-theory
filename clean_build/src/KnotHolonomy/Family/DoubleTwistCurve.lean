import KnotHolonomy.Family.DoubleTwistLayout
import KnotHolonomy.Family.PeriodicCircleCurve

/-!
# Concrete smooth double-twist curve before the global embedding proof

The raw curve is the explicit rounded one-cycle polygon plus four actual
smooth strand corrections on the prescribed source-clock intervals. All
attachment corrections vanish on exact collars. The seam closes by actual
function equality, and the periodic Circle map is constructed from that
proved equality. Global regularity and injectivity are established separately
below; no desired knot-type or unknotting assertion is a field of the curve.
-/

noncomputable section
open Set Function Filter Topology
open scoped Manifold ContDiff BigOperators
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

namespace KnotHolonomy.Family.DoubleTwistCurve
open SmoothTwistBox DoubleTwistLayout SmoothRoundedCorner

/-- Exact affine straight strand used as the common attachment collar. -/
def straight (i : Fin 2) (s : ℝ) : Space := ![s, strandSign i, 0]

/-- Actual smooth displacement from a straight strand to its full-twist strand. -/
def correction (m : ℕ) (i : Fin 2) (s : ℝ) : Space :=
  strand (fullPhase m) i s - straight i s

theorem straight_smooth (i : Fin 2) : ContDiff ℝ ∞ (straight i) := by
  apply contDiff_pi.mpr
  intro j
  fin_cases j
  · exact contDiff_id
  · exact contDiff_const
  · exact contDiff_const

theorem correction_smooth (m : ℕ) (i : Fin 2) : ContDiff ℝ ∞ (correction m i) :=
  (strand_smooth (pairPhase_smooth m (-1) (-1)) i).sub (straight_smooth i)

@[simp] theorem correction_axial (m : ℕ) (i : Fin 2) (s : ℝ) : correction m i s 0 = 0 := by
  simp [correction, strand, straight]

/-- The actual displacement vanishes on the whole proved phase collars. -/
theorem correction_zero_collar (m : ℕ) (i : Fin 2) (s : ℝ)
    (hs : s ≤ 0 ∨ 2 * (m : ℝ) ≤ s) : correction m i s = 0 := by
  rcases hs with hs | hs
  · rw [correction, full_strand_left_collar m i hs]
    exact sub_self _
  · rw [correction, full_strand_right_collar m i hs]
    exact sub_self _

/-- A whole unit source-clock collar precedes every twisted traversal. -/
theorem boxParameter_before (m : ℕ) (b : Fin 4) (t : ℝ)
    (ht : t ≤ boxStart m b + 1) :
    boxParameter m b t ≤ 0 ∨ 2 * (m : ℝ) ≤ boxParameter m b t := by
  fin_cases b <;> simp_all [boxParameter, boxOrientation, boxPhaseStart, boxStart, width]
  all_goals first | (left; linarith) | (right; linarith)

/-- A whole unit source-clock collar follows every twisted traversal. -/
theorem boxParameter_after (m : ℕ) (b : Fin 4) (t : ℝ)
    (ht : boxStart m b + width m - 1 ≤ t) :
    boxParameter m b t ≤ 0 ∨ 2 * (m : ℝ) ≤ boxParameter m b t := by
  fin_cases b <;> simp_all [boxParameter, boxOrientation, boxPhaseStart, boxStart, width]
  all_goals first | (left; linarith) | (right; linarith)

theorem boxStart_nonneg (m : ℕ) (b : Fin 4) : 0 ≤ boxStart m b := by
  have hA := width_ge_two m
  fin_cases b <;> simp [boxStart] <;> linarith

theorem boxEnd_before_period (m : ℕ) (b : Fin 4) :
    boxStart m b + width m - 1 ≤ period m - 1 := by
  have hA := width_ge_two m
  fin_cases b <;> simp [boxStart, period] <;> linarith

/-- The actual raw C-infinity coordinate curve on one full source traversal. -/
def rawCurve (m : ℕ) (t : ℝ) : Space :=
  baseline m t + ∑ b : Fin 4, correction m (boxLabel b) (boxParameter m b t)

theorem rawCurve_smooth (m : ℕ) : ContDiff ℝ ∞ (rawCurve m) := by
  apply ContDiff.add (baseline_smooth m)
  apply ContDiff.sum
  intro b _
  exact (correction_smooth m (boxLabel b)).comp (boxParameter_smooth m b)

/-- Twisting changes height and transverse coordinates, retaining the literal
polygon axial coordinate everywhere. -/
theorem rawCurve_axial (m : ℕ) (t : ℝ) : rawCurve m t 0 = baseline m t 0 := by
  simp [rawCurve, Finset.sum_apply]

/-- The initial source seam is exactly affine on a whole half-line collar. -/
theorem rawCurve_left (m : ℕ) (t : ℝ) (ht : t ≤ 1) :
    rawCurve m t = startPoint + t • runVelocity 0 := by
  have hc : ∀ b : Fin 4, correction m (boxLabel b) (boxParameter m b t) = 0 := by
    intro b
    apply correction_zero_collar
    apply boxParameter_before
    linarith [boxStart_nonneg m b]
  rw [rawCurve, baseline_left m t (by linarith [first_corner_after_seam m])]
  simp [hc]

/-- The final seam has the same affine line and velocity shifted by the period. -/
theorem rawCurve_right (m : ℕ) (t : ℝ) (ht : period m - 1 ≤ t) :
    rawCurve m t = startPoint + (t - period m) • runVelocity 0 := by
  have hc : ∀ b : Fin 4, correction m (boxLabel b) (boxParameter m b t) = 0 := by
    intro b
    apply correction_zero_collar
    apply boxParameter_after
    linarith [boxEnd_before_period m b]
  rw [rawCurve, baseline_right m t (by linarith [last_corner_before_seam m])]
  simp [hc]

/-- Exact source collar gluing; stronger than merely agreeing derivatives. -/
theorem rawCurve_seam (m : ℕ) (t : ℝ) (ht : t ∈ Ioo (-radius) radius) :
    rawCurve m (t + period m) = rawCurve m t := by
  have hl : t ≤ 1 := by dsimp [radius] at ht; linarith [ht.2]
  have hr : period m - 1 ≤ t + period m := by dsimp [radius] at ht; linarith [ht.1]
  rw [rawCurve_right m _ hr, rawCurve_left m t hl]
  rw [show t + period m - period m = t by ring]

/-- Actual smooth periodization supplied by the proved seam collar. -/
def periodicCurve (m : ℕ) : ℝ → Space :=
  PeriodicCircleCurve.periodize (period_pos m) (rawCurve m)

theorem periodicCurve_periodic (m : ℕ) : Function.Periodic (periodicCurve m) (period m) :=
  PeriodicCircleCurve.periodize_periodic (period_pos m) (rawCurve m)

theorem periodicCurve_smooth (m : ℕ) : ContDiff ℝ ∞ (periodicCurve m) :=
  PeriodicCircleCurve.periodize_contDiff (period_pos m) (rawCurve_smooth m)
    radius_pos (rawCurve_seam m)

theorem periodicCurve_eq_raw (m : ℕ) (t : ℝ) (ht : t ∈ Ico 0 (period m)) :
    periodicCurve m t = rawCurve m t :=
  PeriodicCircleCurve.periodize_eq_on_Ico (period_pos m) (rawCurve m) ht

/-- The actual closed smooth source-circle map, without an embedding assumption. -/
def circleCurve (m : ℕ) : Circle → Space :=
  PeriodicCircleCurve.descend (period_pos m) (periodicCurve_periodic m)

theorem circleCurve_smooth (m : ℕ) : ContMDiff (𝓡 1) 𝓘(ℝ, Space) ∞ (circleCurve m) :=
  PeriodicCircleCurve.descend_contMDiff (period_pos m) (periodicCurve_periodic m) (periodicCurve_smooth m)

/-- The circle parametrization follows the actual single source clock. -/
theorem circleCurve_scaled_exp (m : ℕ) (t : ℝ) (ht : t ∈ Ico 0 (period m)) :
    circleCurve m (Circle.exp (2 * Real.pi / period m * t)) = rawCurve m t := by
  rw [circleCurve, PeriodicCircleCurve.descend_scaled_exp]
  exact periodicCurve_eq_raw m t ht

end KnotHolonomy.Family.DoubleTwistCurve
