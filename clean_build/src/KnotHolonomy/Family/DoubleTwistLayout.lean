import KnotHolonomy.Family.SmoothTwistBox
import KnotHolonomy.Family.SmoothRoundedCorner

/-!
# Explicit double-twist source clock and reserved planar layout

The four actual strand traversals and four exterior connectors follow Tran's
one-component eight-edge cycle. The polygon has eight right-angle connector
corners. This file specifies their real clocks, vertices, velocities, and a
jointly explicit smooth hinge curve. It does not assume a closed embedding,
a C-family identification, or an unknotting conclusion.
-/

noncomputable section
open Set Function Topology
open scoped Manifold ContDiff BigOperators
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.Family.DoubleTwistLayout
open SmoothTwistBox SmoothRoundedCorner

/-- Width of one box including a unit straight collar at both ends. -/
def width (m : ℕ) : ℝ := 2 * (m : ℝ) + 2

/-- Clock length of the single eight-edge source traversal. -/
def period (m : ℕ) : ℝ := 8 * width m + 50

/-- A uniform smoothing radius strictly below the corridor spacing. -/
def radius : ℝ := 1 / 4

theorem width_ge_two (m : ℕ) : 2 ≤ width m := by
  dsimp [width]
  have hm := Nat.cast_nonneg (α := ℝ) m
  linarith

theorem period_pos (m : ℕ) : 0 < period m := by
  dsimp [period]
  linarith [width_ge_two m]

theorem period_formula (m : ℕ) : period m = 16 * (m : ℝ) + 66 := by
  dsimp [period, width]
  ring

theorem radius_pos : 0 < radius := by norm_num [radius]

/-- Actual clocks of the eight turns in the four exterior connectors. -/
def cornerTime (m : ℕ) : Fin 8 → ℝ :=
  ![2 * width m + 6, 2 * width m + 8,
    4 * width m + 16, 4 * width m + 18,
    6 * width m + 27, 6 * width m + 34,
    8 * width m + 44, 8 * width m + 47]

/-- Actual coordinates of those turns in the plane z=0. -/
def cornerPoint (m : ℕ) : Fin 8 → Space :=
  ![![2 * width m + 6, 1, 0], ![2 * width m + 6, -1, 0],
    ![-2, -1, 0], ![-2, -3, 0],
    ![2 * width m + 7, -3, 0], ![2 * width m + 7, 4, 0],
    ![-3, 4, 0], ![-3, 1, 0]]

/-- Unit source velocities on the nine straight runs of the baseline polygon. -/
def runVelocity : Fin 9 → Space :=
  ![![1, 0, 0], ![0, -1, 0], ![-1, 0, 0], ![0, -1, 0],
    ![1, 0, 0], ![0, 1, 0], ![-1, 0, 0], ![0, -1, 0], ![1, 0, 0]]

/-- Each actual turn changes from its incoming to its outgoing velocity. -/
def velocityJump (i : Fin 8) : Space := runVelocity i.succ - runVelocity i.castSucc

/-- Beginning point of the cyclic source clock. -/
def startPoint : Space := ![0, 1, 0]

/-- Source edge boundaries: k-upper, right return, l-upper in reverse,
middle, k-lower in reverse, bottom-left, l-lower, outer return. -/
def edgeTime (m : ℕ) : Fin 9 → ℝ :=
  ![0, width m, 2 * width m + 10, 3 * width m + 10,
    3 * width m + 14, 4 * width m + 14, 5 * width m + 24,
    6 * width m + 24, period m]

/-- Physical endpoints of the exact one-component source traversal. -/
def edgePoint (m : ℕ) : Fin 9 → Space :=
  ![![0, 1, 0], ![width m, 1, 0], ![2 * width m + 4, -1, 0],
    ![width m + 4, -1, 0], ![width m, -1, 0], ![0, -1, 0],
    ![width m + 4, -3, 0], ![2 * width m + 4, -3, 0], ![0, 1, 0]]

/-- Clock starts of the four box strand traversals. -/
def boxStart (m : ℕ) : Fin 4 → ℝ :=
  ![0, 2 * width m + 10, 3 * width m + 14, 5 * width m + 24]

/-- The two upper traversals followed by the two lower traversals. -/
def boxLabel : Fin 4 → Fin 2 := ![0, 0, 1, 1]

/-- The actual source directions: upper k and lower l are forward. -/
def boxOrientation : Fin 4 → ℝ := ![1, -1, -1, 1]

/-- Phase source at the start of each forward or reversed box traversal. -/
def boxPhaseStart (m : ℕ) : Fin 4 → ℝ :=
  ![-1, width m - 1, width m - 1, -1]

/-- Phase parameter of the actual strand, as a function of the single clock. -/
def boxParameter (m : ℕ) (b : Fin 4) (t : ℝ) : ℝ :=
  boxOrientation b * (t - boxStart m b) + boxPhaseStart m b

/-- Translation carrying the x-axis strand coordinates into the chosen box. -/
def boxTranslation (m : ℕ) : Fin 4 → Space :=
  ![![1, 0, 0], ![width m + 5, -2, 0],
    ![1, 0, 0], ![width m + 5, -2, 0]]

@[simp] theorem edgeTime_zero (m : ℕ) : edgeTime m 0 = 0 := rfl
@[simp] theorem edgeTime_last (m : ℕ) : edgeTime m 8 = period m := rfl
@[simp] theorem edgePoint_closed (m : ℕ) : edgePoint m 8 = edgePoint m 0 := rfl

theorem boxParameter_smooth (m : ℕ) (b : Fin 4) : ContDiff ℝ ∞ (boxParameter m b) :=
  (contDiff_const.mul (contDiff_id.sub contDiff_const)).add contDiff_const

/-- Every later box starts after a genuine reserved source-clock gap. -/
theorem boxStart_gap (m : ℕ) (i j : Fin 4) (hij : i < j) :
    boxStart m i + width m + 4 ≤ boxStart m j := by
  have hA := width_ge_two m
  fin_cases i <;> fin_cases j <;> simp_all [boxStart] <;> linarith

/-- Every pair of distinct corner clocks is separated by at least two. -/
theorem cornerTime_gap (m : ℕ) (i j : Fin 8) (hij : i < j) :
    cornerTime m i + 2 ≤ cornerTime m j := by
  have hA := width_ge_two m
  fin_cases i <;> fin_cases j <;> simp_all [cornerTime] <;> linarith

theorem cornerTime_ge_first (m : ℕ) (i : Fin 8) : cornerTime m 0 ≤ cornerTime m i := by
  have hA := width_ge_two m
  fin_cases i <;> norm_num [cornerTime] <;> linarith

theorem cornerTime_le_last (m : ℕ) (i : Fin 8) : cornerTime m i ≤ cornerTime m 7 := by
  have hA := width_ge_two m
  fin_cases i <;> norm_num [cornerTime] <;> linarith

/-- Genuine source intervals leave exact straight collars at the initial/final seam. -/
theorem first_corner_after_seam (m : ℕ) : 1 < cornerTime m 0 - radius := by
  dsimp [cornerTime, radius]
  linarith [width_ge_two m]

theorem last_corner_before_seam (m : ℕ) : cornerTime m 7 + radius < period m - 1 := by
  dsimp [cornerTime, radius, period]
  linarith

/-- The actual C-infinity rounded polygon, expressed without piecewise gluing. -/
def baseline (m : ℕ) (t : ℝ) : Space :=
  startPoint + t • runVelocity 0 +
    ∑ i : Fin 8, outgoingWeight radius (t - cornerTime m i) • velocityJump i

theorem baseline_smooth (m : ℕ) : ContDiff ℝ ∞ (baseline m) := by
  apply ContDiff.add
  · exact contDiff_const.add (contDiff_id.smul contDiff_const)
  · apply ContDiff.sum
    intro i _
    exact ((outgoingWeight_smooth radius).comp (contDiff_id.sub contDiff_const)).smul contDiff_const

/-- Before the first rounded corner the baseline is exactly an affine line. -/
theorem baseline_left (m : ℕ) (t : ℝ) (ht : t ≤ cornerTime m 0 - radius) :
    baseline m t = startPoint + t • runVelocity 0 := by
  have hzero : ∀ i : Fin 8, outgoingWeight radius (t - cornerTime m i) = 0 := by
    intro i
    apply outgoingWeight_left radius_pos
    linarith [cornerTime_ge_first m i]
  simp [baseline, hzero]

/-- After the last corner the baseline is the affine continuation through
the same starting point, shifted by one entire source period. -/
theorem baseline_right (m : ℕ) (t : ℝ) (ht : cornerTime m 7 + radius ≤ t) :
    baseline m t = startPoint + (t - period m) • runVelocity 0 := by
  have hfull : ∀ i : Fin 8, outgoingWeight radius (t - cornerTime m i) = t - cornerTime m i := by
    intro i
    apply outgoingWeight_right radius_pos
    linarith [cornerTime_le_last m i]
  unfold baseline
  simp only [hfull]
  ext j
  fin_cases j <;>
    simp [startPoint, runVelocity, velocityJump, cornerTime, period,
      Fin.sum_univ_succ] <;> ring

end KnotHolonomy.Family.DoubleTwistLayout

