import KnotHolonomy.Family.DoubleTwistCurve
import KnotHolonomy.Family.DoubleTwistIntervals
import KnotHolonomy.Family.DoubleTwistRegions

/-!
# Actual pieces of the closed double-twist curve

The nine run maps and eight rounded corner maps are literal coordinate
functions. Their clocks, smoothness, injectivity and nonzero tangent vectors
are proved from these formulas. Evaluations of the global raw curve and
separation of different pieces are supplied by separate proved modules.
-/

noncomputable section
open Set Function
open scoped Manifold ContDiff BigOperators
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

namespace KnotHolonomy.Family.DoubleTwistPieceData
open SmoothTwistBox DoubleTwistLayout DoubleTwistCurve DoubleTwistIntervals
open SmoothRoundedCorner

/-- The nine actual affine runs of the reserved connector polygon. -/
def runAffine (m : ℕ) (r : Fin 9) (t : ℝ) : Space :=
  ![![t, 1, 0], ![2 * width m + 6, 2 * width m + 7 - t, 0],
    ![4 * width m + 14 - t, -1, 0], ![-2, 4 * width m + 15 - t, 0],
    ![t - 4 * width m - 20, -3, 0], ![2 * width m + 7, t - 6 * width m - 30, 0],
    ![8 * width m + 41 - t, 4, 0], ![-3, 8 * width m + 48 - t, 0],
    ![t - period m, 1, 0]] r

/-- Actual smooth strand corrections on the three horizontal runs that carry
boxes. Run two traverses the upper second box and lower first box in reverse. -/
def runCorrection (m : ℕ) (t : ℝ) : Fin 9 → Space :=
  ![correction m 0 (t - 1), 0,
    correction m 0 (3 * width m + 9 - t) + correction m 1 (4 * width m + 13 - t),
    0, correction m 1 (t - 5 * width m - 25), 0, 0, 0, 0]

/-- Each run is an actual map into three-space, with its prescribed twists. -/
def runPoint (m : ℕ) (r : Fin 9) (t : ℝ) : Space :=
  runAffine m r t + runCorrection m t r

/-- Coordinate which recovers the actual clock along a run. -/
def runClockAxis : Fin 9 → Fin 3 := ![0, 1, 0, 1, 0, 1, 0, 1, 0]

def runClockSlope : Fin 9 → ℝ := ![1, -1, -1, -1, 1, 1, -1, -1, 1]

def runClockOffset (m : ℕ) : Fin 9 → ℝ :=
  ![0, 2 * width m + 7, 4 * width m + 14, 4 * width m + 15,
    -4 * width m - 20, -6 * width m - 30, 8 * width m + 41,
    8 * width m + 48, -period m]

theorem runAffine_smooth (m : ℕ) (r : Fin 9) : ContDiff ℝ ∞ (runAffine m r) := by
  apply contDiff_pi.mpr
  intro a
  fin_cases r <;> fin_cases a <;> simp [runAffine] <;> fun_prop

theorem runCorrection_smooth (m : ℕ) (r : Fin 9) :
    ContDiff ℝ ∞ (fun t => runCorrection m t r) := by
  fin_cases r
  · exact (correction_smooth m 0).comp (contDiff_id.sub contDiff_const)
  · exact contDiff_const
  · exact ((correction_smooth m 0).comp (contDiff_const.sub contDiff_id)).add
      ((correction_smooth m 1).comp (contDiff_const.sub contDiff_id))
  · exact contDiff_const
  · exact (correction_smooth m 1).comp ((contDiff_id.sub contDiff_const).sub contDiff_const)
  · exact contDiff_const
  · exact contDiff_const
  · exact contDiff_const
  · exact contDiff_const

theorem runPoint_smooth (m : ℕ) (r : Fin 9) : ContDiff ℝ ∞ (runPoint m r) :=
  (runAffine_smooth m r).add (runCorrection_smooth m r)

/-- The source clock is an exact coordinate equality, including all twists. -/
theorem runPoint_clock_eq (m : ℕ) (r : Fin 9) (t : ℝ) :
    runPoint m r t (runClockAxis r) = runClockSlope r * t + runClockOffset m r := by
  fin_cases r <;>
    simp [runPoint, runAffine, runCorrection, runClockAxis, runClockSlope, runClockOffset] <;> ring

theorem runClockSlope_ne_zero (r : Fin 9) : runClockSlope r ≠ 0 := by
  fin_cases r <;> norm_num [runClockSlope]

theorem runClockSlope_abs (r : Fin 9) : |runClockSlope r| = 1 := by
  fin_cases r <;> norm_num [runClockSlope]

/-- Actual global injectivity of each individual run follows from its clock. -/
theorem runPoint_injective (m : ℕ) (r : Fin 9) : Injective (runPoint m r) := by
  intro t u h
  have hc := congrFun h (runClockAxis r)
  rw [runPoint_clock_eq, runPoint_clock_eq] at hc
  exact mul_left_cancel₀ (runClockSlope_ne_zero r) (add_right_cancel hc)

/-- The actual ordinary tangent vector retains its nonzero clock component. -/
theorem runPoint_deriv_clock (m : ℕ) (r : Fin 9) (t : ℝ) :
    deriv (runPoint m r) t (runClockAxis r) = runClockSlope r := by
  have hd := ((runPoint_smooth m r).differentiable (by simp) t).hasDerivAt
  have hc := (ContinuousLinearMap.proj (runClockAxis r) : Space →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t hd
  have hi : HasDerivAt (fun s => runPoint m r s (runClockAxis r)) (runClockSlope r) t := by
    convert ((hasDerivAt_id t).const_mul (runClockSlope r)).add_const (runClockOffset m r) using 1
    · funext s
      exact runPoint_clock_eq m r s
    · simp
  exact hc.unique hi

theorem runPoint_deriv_ne_zero (m : ℕ) (r : Fin 9) (t : ℝ) :
    deriv (runPoint m r) t ≠ 0 := by
  intro hz
  have hc := runPoint_deriv_clock m r t
  rw [hz] at hc
  exact runClockSlope_ne_zero r hc.symm

/-- Actual baseline velocities are signed distinct coordinate axes. -/
theorem runVelocity_eq_signed_axis (r : Fin 9) :
    runVelocity r = runClockSlope r • axis (runClockAxis r) := by
  ext a
  fin_cases r <;> fin_cases a <;>
    norm_num [runVelocity, runClockSlope, runClockAxis, axis, Pi.single_apply]

theorem cornerAxes_ne (i : Fin 8) : runClockAxis i.castSucc ≠ runClockAxis i.succ := by
  fin_cases i <;> norm_num [runClockAxis]

/-- The two actual tangent directions at every reserved turn are independent. -/
theorem cornerDirections_independent (i : Fin 8) :
    LinearIndependent ℝ ![runVelocity i.castSucc, runVelocity i.succ] := by
  rw [runVelocity_eq_signed_axis, runVelocity_eq_signed_axis]
  exact signedAxes_linearIndependent _ _ (cornerAxes_ne i) _ _
    (runClockSlope_ne_zero i.castSucc) (runClockSlope_ne_zero i.succ)

/-- Actual corner map at its common global source clock. -/
def cornerCurve (m : ℕ) (i : Fin 8) (t : ℝ) : Space :=
  corner radius (cornerPoint m i) (runVelocity i.castSucc) (runVelocity i.succ)
    (t - cornerTime m i)

/-- Actual continuous linear clock on the two corner directions. -/
def cornerClock (i : Fin 8) : Space →L[ℝ] ℝ :=
  SmoothRoundedCorner.cornerClock (cornerDirections_independent i)

theorem cornerCurve_smooth (m : ℕ) (i : Fin 8) : ContDiff ℝ ∞ (cornerCurve m i) :=
  (corner_smooth radius (cornerPoint m i) (runVelocity i.castSucc) (runVelocity i.succ)).comp
    (contDiff_id.sub contDiff_const)

/-- The concrete corner clock recovers the actual shifted global parameter. -/
theorem cornerCurve_clock_eq (m : ℕ) (i : Fin 8) (t : ℝ) :
    cornerClock i (cornerCurve m i t - cornerPoint m i) = t - cornerTime m i :=
  cornerClock_corner radius (cornerPoint m i) (cornerDirections_independent i) _

theorem cornerCurve_injective (m : ℕ) (i : Fin 8) : Injective (cornerCurve m i) := by
  intro t u h
  have hc := congrArg (fun p => cornerClock i (p - cornerPoint m i)) h
  rw [cornerCurve_clock_eq, cornerCurve_clock_eq] at hc
  linarith

theorem cornerCurve_deriv_clock (m : ℕ) (i : Fin 8) (t : ℝ) :
    cornerClock i (deriv (cornerCurve m i) t) = 1 := by
  have hd := ((cornerCurve_smooth m i).differentiable (by simp) t).hasDerivAt
  have hc := (cornerClock i).hasFDerivAt.comp_hasDerivAt t (hd.sub_const (cornerPoint m i))
  have hi : HasDerivAt (fun s => cornerClock i (cornerCurve m i s - cornerPoint m i)) 1 t := by
    convert (hasDerivAt_id t).sub_const (cornerTime m i) using 1
    funext s
    exact cornerCurve_clock_eq m i s
  simpa using hc.unique hi

theorem cornerCurve_deriv_ne_zero (m : ℕ) (i : Fin 8) (t : ℝ) :
    deriv (cornerCurve m i) t ≠ 0 := by
  intro hz
  have hc := cornerCurve_deriv_clock m i t
  rw [hz, map_zero] at hc
  exact zero_ne_one hc

/-- The actual smoothed corner stays inside its reserved coordinate cube. -/
theorem cornerCurve_mem_cornerCube (m : ℕ) (i : Fin 8) (t : ℝ)
    (ht : t ∈ cornerInterval m i) : cornerCurve m i t ∈ DoubleTwistRegions.cornerCube m i := by
  have habs : |t - cornerTime m i| ≤ radius := by
    rcases ht with ⟨hl, hr⟩
    change cornerTime m i - radius ≤ t at hl
    change t ≤ cornerTime m i + radius at hr
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hc := canonicalCorner_mem_Icc radius (cornerPoint m i)
    (runClockAxis i.castSucc) (runClockAxis i.succ) (cornerAxes_ne i)
    (runClockSlope i.castSucc) (runClockSlope i.succ)
    (by rw [runClockSlope_abs]) (by rw [runClockSlope_abs]) habs
  simp only [canonicalCorner, ← runVelocity_eq_signed_axis] at hc
  change cornerCurve m i t ∈ Icc (fun k => cornerPoint m i k - radius)
    (fun k => cornerPoint m i k + radius)
  exact hc

end KnotHolonomy.Family.DoubleTwistPieceData
