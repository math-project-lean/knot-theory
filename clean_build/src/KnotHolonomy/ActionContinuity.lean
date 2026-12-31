import KnotHolonomy.ActionBounds
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Continuity and elementary bounds for the normalized boundary primitive

These results concern the explicitly defined real integral.  They do not
identify the integral with a Chern--Simons functional or a knot invariant.
-/

namespace KnotHolonomy

open Set
open scoped Interval

/-- A continuous phase has a continuous normalized primitive on its closed interval. -/
theorem boundaryAction_continuousOn {beta : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hcont : ContinuousOn beta (Icc a b)) :
    ContinuousOn (boundaryAction beta a) (Icc a b) := by
  have hint : IntervalIntegrable beta MeasureTheory.volume a b :=
    hcont.intervalIntegrable_of_Icc hab
  have hprimitive := intervalIntegral.continuousOn_primitive_interval' hint
    (show a ∈ uIcc a b from left_mem_uIcc)
  rw [uIcc_of_le hab] at hprimitive
  exact continuousOn_const.mul hprimitive

/-- The normalized primitive vanishes at its lower endpoint. -/
@[simp] theorem boundaryAction_self (beta : ℝ → ℝ) (a : ℝ) :
    boundaryAction beta a a = 0 := by
  simp [boundaryAction]

/-- A phase in `[-2*pi,0]` gives explicit upper and lower bounds for the primitive. -/
theorem boundaryAction_bounds {beta : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hcont : ContinuousOn beta (Icc a b))
    (hphase : ∀ t ∈ Icc a b, -2 * Real.pi ≤ beta t ∧ beta t ≤ 0) :
    0 ≤ boundaryAction beta a b ∧
      boundaryAction beta a b ≤ 2 * (b - a) / Real.pi := by
  have hint : IntervalIntegrable beta MeasureTheory.volume a b :=
    hcont.intervalIntegrable_of_Icc hab
  have hintlo : (b - a) * (-2 * Real.pi) ≤ ∫ t in a..b, beta t := by
    have h := intervalIntegral.integral_mono_on hab
      (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => -2 * Real.pi)
        MeasureTheory.volume a b) hint (fun t ht => (hphase t ht).1)
    simpa only [intervalIntegral.integral_const, smul_eq_mul, mul_zero] using h
  have hinthi : (∫ t in a..b, beta t) ≤ 0 := by
    have h := intervalIntegral.integral_mono_on hab hint
      (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => (0 : ℝ))
        MeasureTheory.volume a b) (fun t ht => (hphase t ht).2)
    simpa only [intervalIntegral.integral_const, smul_eq_mul, mul_zero] using h
  have hpi : 0 < Real.pi ^ 2 := sq_pos_of_pos Real.pi_pos
  have hformula : boundaryAction beta a b = -(∫ t in a..b, beta t) / Real.pi ^ 2 := by
    unfold boundaryAction
    ring
  rw [hformula]
  constructor
  · exact div_nonneg (neg_nonneg.mpr hinthi) hpi.le
  · apply (div_le_iff₀ hpi).mpr
    have hcancel : (2 * (b - a) / Real.pi) * Real.pi ^ 2 = 2 * Real.pi * (b - a) := by
      field_simp
    rw [hcancel]
    nlinarith

/-- The same boundary primitive expressed in the holonomy variable. -/
noncomputable def holonomyAction (beta : ℝ → ℝ) (w0 w : ℝ) : ℝ :=
  boundaryAction beta (2 * Real.pi * w0) (2 * Real.pi * w)

/-- Continuity of the holonomy primitive follows from continuity of the phase. -/
theorem holonomyAction_continuousOn {beta : ℝ → ℝ} {w0 hi : ℝ}
    (h0h : w0 ≤ hi)
    (hcont : ContinuousOn beta (Icc (2 * Real.pi * w0) (2 * Real.pi * hi))) :
    ContinuousOn (holonomyAction beta w0) (Icc w0 hi) := by
  have hpos : 0 ≤ 2 * Real.pi := by positivity
  have hbase := boundaryAction_continuousOn (mul_le_mul_of_nonneg_left h0h hpos) hcont
  have hscale : Continuous (fun w : ℝ => 2 * Real.pi * w) :=
    continuous_const.mul continuous_id
  exact hbase.comp hscale.continuousOn (fun w hw =>
    ⟨mul_le_mul_of_nonneg_left hw.1 hpos, mul_le_mul_of_nonneg_left hw.2 hpos⟩)

/-- The holonomy primitive is exactly zero at birth. -/
@[simp] theorem holonomyAction_self (beta : ℝ → ℝ) (w0 : ℝ) :
    holonomyAction beta w0 w0 = 0 := by
  simp [holonomyAction]

/-- Pointwise bounds in holonomy coordinates. -/
theorem holonomyAction_bounds {beta : ℝ → ℝ} {w0 w : ℝ}
    (hw : w0 ≤ w)
    (hcont : ContinuousOn beta (Icc (2 * Real.pi * w0) (2 * Real.pi * w)))
    (hphase : ∀ t ∈ Icc (2 * Real.pi * w0) (2 * Real.pi * w),
      -2 * Real.pi ≤ beta t ∧ beta t ≤ 0) :
    0 ≤ holonomyAction beta w0 w ∧ holonomyAction beta w0 w ≤ 4 * (w - w0) := by
  have h := boundaryAction_bounds (mul_le_mul_of_nonneg_left hw (by positivity)) hcont hphase
  have hscale : 2 * (2 * Real.pi * w - 2 * Real.pi * w0) / Real.pi = 4 * (w - w0) := by
    field_simp
    ring
  exact ⟨h.1, h.2.trans_eq hscale⟩

/-- Bounds throughout a fixed closed holonomy interval, from phase data on that interval. -/
theorem holonomyAction_bounds_on {beta : ℝ → ℝ} {w0 hi w : ℝ}
    (hw : w ∈ Icc w0 hi)
    (hcont : ContinuousOn beta (Icc (2 * Real.pi * w0) (2 * Real.pi * hi)))
    (hphase : ∀ t ∈ Icc (2 * Real.pi * w0) (2 * Real.pi * hi),
      -2 * Real.pi ≤ beta t ∧ beta t ≤ 0) :
    0 ≤ holonomyAction beta w0 w ∧ holonomyAction beta w0 w ≤ 4 * (w - w0) := by
  have hsubset : Icc (2 * Real.pi * w0) (2 * Real.pi * w) ⊆
      Icc (2 * Real.pi * w0) (2 * Real.pi * hi) :=
    Icc_subset_Icc le_rfl (mul_le_mul_of_nonneg_left hw.2 (by positivity))
  exact holonomyAction_bounds hw.1 (hcont.mono hsubset) (fun t ht => hphase t (hsubset ht))

end KnotHolonomy


