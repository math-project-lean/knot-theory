import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Elementary bounds for a boundary phase primitive

This file concerns a real interval integral and elementary real inequalities.
The hypotheses on `beta` are explicit: continuity, a nonpositive phase, and a
uniform negative phase on a terminal window.  No identification with an actual
Chern--Simons functional or knot invariant is asserted here.
-/

namespace KnotHolonomy

open Set
open scoped Interval

/-- The boundary primitive, with the normalization used in the audit. -/
noncomputable def boundaryAction (beta : ℝ → ℝ) (theta0 theta : ℝ) : ℝ :=
  -(1 / Real.pi ^ 2) * ∫ t in theta0..theta, beta t

/-- Discarding an initial interval with nonpositive phase gives an action
lower bound from any uniform negative bound on the terminal window. -/
theorem boundaryAction_lower_of_window
    {beta : ℝ → ℝ} {theta0 a b c : ℝ}
    (h0a : theta0 ≤ a) (hab : a ≤ b)
    (hcont : ContinuousOn beta (Icc theta0 b))
    (hnonpos : ∀ t ∈ Icc theta0 b, beta t ≤ 0)
    (hwindow : ∀ t ∈ Icc a b, beta t ≤ -c) :
    c * (b - a) / Real.pi ^ 2 ≤ boundaryAction beta theta0 b := by
  have h0b : theta0 ≤ b := h0a.trans hab
  have hleft : ContinuousOn beta (Icc theta0 a) :=
    hcont.mono (Icc_subset_Icc le_rfl hab)
  have hright : ContinuousOn beta (Icc a b) :=
    hcont.mono (Icc_subset_Icc h0a le_rfl)
  have hleftInt : IntervalIntegrable beta MeasureTheory.volume theta0 a :=
    hleft.intervalIntegrable_of_Icc h0a
  have hrightInt : IntervalIntegrable beta MeasureTheory.volume a b :=
    hright.intervalIntegrable_of_Icc hab
  have hleft_le : (∫ t in theta0..a, beta t) ≤ 0 := by
    have h := intervalIntegral.integral_mono_on h0a hleftInt
      (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => (0 : ℝ))
        MeasureTheory.volume theta0 a) (fun t ht =>
        hnonpos t ⟨ht.1, ht.2.trans hab⟩)
    simpa using h
  have hright_le : (∫ t in a..b, beta t) ≤ (b - a) * (-c) := by
    have h := intervalIntegral.integral_mono_on hab hrightInt
      (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => -c)
        MeasureTheory.volume a b) hwindow
    simpa using h
  have hsplit := intervalIntegral.integral_add_adjacent_intervals hleftInt hrightInt
  have htotal : (∫ t in theta0..b, beta t) ≤ -(c * (b - a)) := by
    linarith
  have hpi : 0 < Real.pi ^ 2 := sq_pos_of_pos Real.pi_pos
  unfold boundaryAction
  apply (div_le_iff₀ hpi).2
  have hidentity : -(1 / Real.pi ^ 2) * (∫ t in theta0..b, beta t) *
      Real.pi ^ 2 = -(∫ t in theta0..b, beta t) := by
    field_simp
  rw [hidentity]
  linarith

/-- The explicit audit constant holds for every real `m ≥ 2`, hence in
particular for every integer parameter `m ≥ 2`.  The phase hypotheses remain
assumptions; this theorem is an integral estimate, not a CS calibration. -/
theorem boundaryAction_lower_all_m
    {beta : ℝ → ℝ} {theta0 m : ℝ} (hm : 2 ≤ m)
    (h0 : theta0 ≤ 11 / (20 * m))
    (hcont : ContinuousOn beta (Icc theta0 (3 / (5 * m))))
    (hnonpos : ∀ t ∈ Icc theta0 (3 / (5 * m)), beta t ≤ 0)
    (hwindow : ∀ t ∈ Icc (11 / (20 * m)) (3 / (5 * m)),
      beta t ≤ -(24 / 145 : ℝ)) :
    6 / (725 * Real.pi ^ 2 * m) ≤
      boundaryAction beta theta0 (3 / (5 * m)) := by
  have hmpos : 0 < m := by linarith
  have hab : 11 / (20 * m) ≤ 3 / (5 * m) := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).2
    nlinarith
  have h := boundaryAction_lower_of_window h0 hab hcont hnonpos hwindow
  have hconstant : (24 / 145 : ℝ) * (3 / (5 * m) - 11 / (20 * m)) /
      Real.pi ^ 2 = 6 / (725 * Real.pi ^ 2 * m) := by
    field_simp
    ring
  rw [hconstant] at h
  exact h

/-- The normalized boundary primitive grows at least as `m / 87` under the
same phase hypotheses.  This is a ratio of the defined integral; it is not
an identification with any knot invariant. -/
theorem boundaryAction_ratio_lower_all_m
    {beta : ℝ → ℝ} {theta0 m : ℝ} (hm : 2 ≤ m)
    (h0 : theta0 ≤ 11 / (20 * m))
    (hcont : ContinuousOn beta (Icc theta0 (3 / (5 * m))))
    (hnonpos : ∀ t ∈ Icc theta0 (3 / (5 * m)), beta t ≤ 0)
    (hwindow : ∀ t ∈ Icc (11 / (20 * m)) (3 / (5 * m)),
      beta t ≤ -(24 / 145 : ℝ)) :
    m / 87 ≤ boundaryAction beta theta0 (3 / (5 * m)) /
      (8 * (3 / (10 * Real.pi * m)) ^ 2) := by
  have hmpos : 0 < m := by linarith
  have hdpos : 0 < 8 * (3 / (10 * Real.pi * m)) ^ 2 := by
    positivity
  have h := div_le_div_of_nonneg_right
    (boundaryAction_lower_all_m hm h0 hcont hnonpos hwindow) hdpos.le
  have hconstant : 6 / (725 * Real.pi ^ 2 * m) /
      (8 * (3 / (10 * Real.pi * m)) ^ 2) = m / 87 := by
    field_simp [ne_of_gt hmpos, Real.pi_ne_zero]
    ring
  rwa [hconstant] at h



/-- A global arctangent lower bound obtained from its derivative on `[0,x]`. -/
theorem div_one_add_sq_le_arctan {x : ℝ} (hx : 0 ≤ x) :
    x / (1 + x ^ 2) ≤ Real.arctan x := by
  have hderiv : ∀ t ∈ interior (Set.Icc 0 x),
      1 / (1 + x ^ 2) ≤ deriv Real.arctan t := by
    intro t ht
    have ht' : t ∈ Set.Icc 0 x := interior_subset ht
    rw [Real.deriv_arctan]
    apply one_div_le_one_div_of_le
    · positivity
    · nlinarith [mul_nonneg (sub_nonneg.mpr ht'.2) (add_nonneg hx ht'.1)]
  have h := (convex_Icc (0 : ℝ) x).mul_sub_le_image_sub_of_le_deriv
    Real.continuous_arctan.continuousOn
    Real.differentiable_arctan.differentiableOn hderiv
    0 ⟨le_rfl, hx⟩ x ⟨hx, le_rfl⟩ hx
  simpa [Real.arctan_zero, div_eq_mul_inv, mul_comm] using h

/-- The exact phase constant at the rational test argument `1 / 12`. -/
theorem rational_le_twice_arctan :
    (24 : ℝ) / 145 ≤ 2 * Real.arctan (1 / 12) := by
  have h := div_one_add_sq_le_arctan (x := (1 : ℝ) / 12) (by norm_num)
  norm_num at h
  linarith



/-- The phase-ratio estimate is uniform in every real parameter `m ≥ 2`.
The input `u > 1 / 3` is an explicit hypothesis. -/
theorem phase_ratio_gt_one_twelfth
    {m u theta : ℝ} (hm : 2 ≤ m) (hu : (1 : ℝ) / 3 < u)
    (hupi : u < Real.pi / 2) (htheta : 0 < theta)
    (htheta_upper : theta ≤ 3 / (5 * m)) :
    (1 : ℝ) / 12 <
      Real.tan (u / (2 * m)) * Real.tan u * Real.cos theta / Real.sin theta := by
  have hmpos : 0 < m := by linarith
  have hupos : 0 < u := by linarith
  have htheta_mul : theta * (5 * m) ≤ 3 :=
    (le_div_iff₀ (by positivity)).mp htheta_upper
  have htheta_small : theta ≤ (3 : ℝ) / 10 := by
    nlinarith [mul_nonneg (show 0 ≤ m - 2 by linarith) htheta.le]
  have htheta_sq : theta ^ 2 ≤ (9 : ℝ) / 100 := by
    nlinarith [mul_nonneg htheta.le (show 0 ≤ 3 / 10 - theta by linarith)]
  have hcos : (191 : ℝ) / 200 ≤ Real.cos theta := by
    nlinarith [Real.one_sub_sq_div_two_le_cos (x := theta)]
  have hsinpos : 0 < Real.sin theta :=
    Real.sin_pos_of_pos_of_lt_pi htheta (by linarith)
  have hxpos : 0 < u / (2 * m) := by positivity
  have hxle : u / (2 * m) ≤ u :=
    div_le_self hupos.le (by linarith)
  have htanx : u / (2 * m) ≤ Real.tan (u / (2 * m)) :=
    Real.le_tan hxpos.le (hxle.trans_lt hupi)
  have htanu : u ≤ Real.tan u := Real.le_tan hupos.le hupi
  have hprod : (u / (2 * m)) * u ≤ Real.tan (u / (2 * m)) * Real.tan u :=
    mul_le_mul htanx htanu hupos.le (hxpos.le.trans htanx)
  have hnum : (u / (2 * m)) * u * ((191 : ℝ) / 200) ≤
      Real.tan (u / (2 * m)) * Real.tan u * Real.cos theta :=
    mul_le_mul hprod hcos (by norm_num)
      ((mul_nonneg hxpos.le hupos.le).trans hprod)
  have hstrict : (1 : ℝ) / 12 * theta <
      (u / (2 * m)) * u * ((191 : ℝ) / 200) := by
    calc
      (1 : ℝ) / 12 * theta < 191 * u ^ 2 / (400 * m) := by
        apply (lt_div_iff₀ (by positivity)).mpr
        nlinarith [sq_nonneg (u - 1 / 3)]
      _ = (u / (2 * m)) * u * ((191 : ℝ) / 200) := by
        field_simp
        ring
  apply (lt_div_iff₀ hsinpos).mpr
  calc
    (1 : ℝ) / 12 * Real.sin theta ≤ (1 : ℝ) / 12 * theta :=
      mul_le_mul_of_nonneg_left (Real.sin_le htheta.le) (by norm_num)
    _ < (u / (2 * m)) * u * ((191 : ℝ) / 200) := hstrict
    _ ≤ Real.tan (u / (2 * m)) * Real.tan u * Real.cos theta := hnum


/-- The arctangent phase has the required uniform lower magnitude. -/
theorem twice_arctan_phase_ratio_lower
    {m u theta : ℝ} (hm : 2 ≤ m) (hu : (1 : ℝ) / 3 < u)
    (hupi : u < Real.pi / 2) (htheta : 0 < theta)
    (htheta_upper : theta ≤ 3 / (5 * m)) :
    (24 : ℝ) / 145 ≤ 2 * Real.arctan
      (Real.tan (u / (2 * m)) * Real.tan u * Real.cos theta / Real.sin theta) := by
  have hr := phase_ratio_gt_one_twelfth hm hu hupi htheta htheta_upper
  have ha := Real.arctan_le_arctan_iff.mpr hr.le
  linarith [rational_le_twice_arctan]

/-- The two branch descriptions are hypotheses, rather than an implicit
claim to have constructed a continuous longitude phase.  On the lower branch
we assume the arctangent formula; on the upper branch we assume `beta ≤ -pi`.
The diagonal relation needed to establish `u > 1 / 3` is not proved here. -/
theorem phase_upper_of_branch_hypotheses
    {beta m u theta : ℝ} (hm : 2 ≤ m) (hu : (1 : ℝ) / 3 < u)
    (htheta : 0 < theta) (htheta_upper : theta ≤ 3 / (5 * m))
    (hlow : u < Real.pi / 2 → beta = -2 * Real.arctan
      (Real.tan (u / (2 * m)) * Real.tan u * Real.cos theta / Real.sin theta))
    (hhigh : Real.pi / 2 ≤ u → beta ≤ -Real.pi) :
    beta ≤ -(24 / 145 : ℝ) := by
  by_cases hupi : u < Real.pi / 2
  · rw [hlow hupi]
    linarith [twice_arctan_phase_ratio_lower hm hu hupi htheta htheta_upper]
  · have h := hhigh (le_of_not_gt hupi)
    linarith [Real.two_le_pi]

/-- Assembly of the real-analysis layer from explicit branch hypotheses.
This theorem still assumes a continuous nonpositive phase, the window bound
`u > 1 / 3`, and the two phase formulas; it makes no CS/invariant claim. -/
theorem boundaryAction_lower_of_branch_hypotheses
    {beta u : ℝ → ℝ} {theta0 m : ℝ} (hm : 2 ≤ m)
    (h0 : theta0 ≤ 11 / (20 * m))
    (hcont : ContinuousOn beta (Icc theta0 (3 / (5 * m))))
    (hnonpos : ∀ t ∈ Icc theta0 (3 / (5 * m)), beta t ≤ 0)
    (hu : ∀ t ∈ Icc (11 / (20 * m)) (3 / (5 * m)), (1 : ℝ) / 3 < u t)
    (hlow : ∀ t ∈ Icc (11 / (20 * m)) (3 / (5 * m)),
      u t < Real.pi / 2 → beta t = -2 * Real.arctan
        (Real.tan (u t / (2 * m)) * Real.tan (u t) * Real.cos t / Real.sin t))
    (hhigh : ∀ t ∈ Icc (11 / (20 * m)) (3 / (5 * m)),
      Real.pi / 2 ≤ u t → beta t ≤ -Real.pi) :
    6 / (725 * Real.pi ^ 2 * m) ≤
      boundaryAction beta theta0 (3 / (5 * m)) := by
  apply boundaryAction_lower_all_m hm h0 hcont hnonpos
  intro t ht
  have hmpos : 0 < m := by linarith
  have htpos : 0 < t := lt_of_lt_of_le (by positivity) ht.1
  exact phase_upper_of_branch_hypotheses hm (hu t ht) htpos ht.2
    (hlow t ht) (hhigh t ht)
end KnotHolonomy



