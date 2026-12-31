import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic

namespace KnotHolonomy

/-- Endpoint windows bound the integer period shift; the range is proved, not assumed. -/
theorem endpoint_shift_bounds (m w v e : ℝ) (ell j : ℤ)
    (hd : 0 < v - w)
    (hsq0 : 2 * m * w ^ 2 < v - w)
    (hsq1 : 4 * m * v ^ 2 < 3 * (v - w))
    (he0 : 0 ≤ e) (he1 : e ≤ 4 * (v - w))
    (hg00 : 0 ≤ -(ell : ℝ) + (j : ℝ) * (2 * w - 1 / 2))
    (hg01 : -(ell : ℝ) + (j : ℝ) * (2 * w - 1 / 2) ≤ 8 * m * w ^ 2)
    (hg10 : 0 ≤ e - (ell : ℝ) + (j : ℝ) * (2 * v - 1 / 2))
    (hg11 : e - (ell : ℝ) + (j : ℝ) * (2 * v - 1 / 2) ≤ 8 * m * v ^ 2) :
    -3 ≤ j ∧ j ≤ 2 := by
  constructor
  · by_contra hj
    have hjR : (j : ℝ) ≤ -4 := by exact_mod_cast (show j ≤ -4 by omega)
    have hp := mul_nonneg (show 0 ≤ -(j : ℝ) - 4 by linarith) hd.le
    nlinarith
  · by_contra hj
    have hjR : (3 : ℝ) ≤ (j : ℝ) := by exact_mod_cast (show 3 ≤ j by omega)
    have hp := mul_nonneg (show 0 ≤ (j : ℝ) - 3 by linarith) hd.le
    nlinarith

/-- A narrow birth window excludes all remaining integral lift shifts. -/
theorem birth_window_lock (w g : ℝ) (ell j : ℤ)
    (hw : 0 < w) (hwsmall : w < 1 / 20)
    (hg0 : 0 ≤ g) (hgw : g < w)
    (hformula : g = -(ell : ℝ) + (j : ℝ) * (2 * w - 1 / 2))
    (hjlo : -3 ≤ j) (hjhi : j ≤ 2) : ell = 0 ∧ j = 0 := by
  have hjloR : (-3 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hjlo
  have hjhiR : (j : ℝ) ≤ (2 : ℝ) := by exact_mod_cast hjhi
  have hp0 := mul_nonneg (show 0 ≤ (j : ℝ) + 3 by linarith) hw.le
  have hp1 := mul_nonneg (show 0 ≤ 2 - (j : ℝ) by linarith) hw.le
  have hkloR : (-1 : ℝ) < ((2 * ell + j : ℤ) : ℝ) := by
    push_cast
    nlinarith
  have hkhiR : ((2 * ell + j : ℤ) : ℝ) < (1 : ℝ) := by
    push_cast
    nlinarith
  have hklo : -1 < 2 * ell + j := by exact_mod_cast hkloR
  have hkhi : 2 * ell + j < 1 := by exact_mod_cast hkhiR
  have hk : 2 * ell + j = 0 := by omega
  have hkR : (2 : ℝ) * (ell : ℝ) + (j : ℝ) = 0 := by exact_mod_cast hk
  have hjnonneg : 0 ≤ j := by
    by_contra hj
    have hjR : (j : ℝ) ≤ -1 := by exact_mod_cast (show j ≤ -1 by omega)
    have hp := mul_nonneg (show 0 ≤ -(j : ℝ) - 1 by linarith) hw.le
    nlinarith
  have hjnonpos : j ≤ 0 := by
    by_contra hj
    have hjR : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast (show 1 ≤ j by omega)
    have hp := mul_nonneg (show 0 ≤ (j : ℝ) - 1 by linarith) hw.le
    nlinarith
  constructor <;> omega

/-- Elementary numerical bounds needed for the two-endpoint locking argument. -/
theorem lock_numeric_bounds (m w : ℝ) (hm : 2 ≤ m) (hw : 0 < w)
    (ha : m * w ≤ 91 / (360 * Real.pi)) :
    let v := 3 / (10 * Real.pi * m)
    0 < v - w ∧ w < 1 / 20 ∧ 8 * m * w ^ 2 < w ∧
      2 * m * w ^ 2 < v - w ∧ 4 * m * v ^ 2 < 3 * (v - w) := by
  dsimp only
  let a := m * w
  let b := 3 / (10 * Real.pi)
  let v := 3 / (10 * Real.pi * m)
  have hm0 : 0 < m := by linarith
  have ha0 : 0 < a := mul_pos hm0 hw
  have hb0 : 0 < b := by dsimp [b]; positivity
  have hpi := Real.pi_gt_three
  have hap : a * (360 * Real.pi) ≤ 91 := (le_div_iff₀ (by positivity)).mp ha
  have hbp : b * Real.pi = 3 / 10 := by dsimp [b]; field_simp
  have hbsmall : b < 1 / 10 := by nlinarith
  have hasmall : a < 1 / 11 := by nlinarith [mul_pos ha0 (show 0 < Real.pi - 3 by linarith)]
  have hab : 13 * a < 11 * b := by
    by_contra hn
    have hp := mul_nonneg (show 0 ≤ 13 * a - 11 * b by linarith) Real.pi_pos.le
    nlinarith
  have hsq0 : 2 * a ^ 2 < b - a := by
    nlinarith [mul_pos ha0 (show 0 < 1 / 11 - a by linarith)]
  have hsq1 : 4 * b ^ 2 < 3 * (b - a) := by
    nlinarith [mul_pos hb0 (show 0 < 1 / 10 - b by linarith)]
  have hmv : m * v = b := by dsimp [v, b]; field_simp
  have hwsmall : w < 1 / 20 := by
    have hmw := mul_nonneg (show 0 ≤ m - 2 by linarith) hw.le
    dsimp [a] at hasmall
    nlinarith
  have hbirth : 8 * m * w ^ 2 < w := by
    have hp := mul_pos (show 0 < 1 - 8 * a by linarith) hw
    dsimp [a] at hp
    nlinarith
  have hsq0' : 2 * m * w ^ 2 < v - w := by
    apply (mul_lt_mul_iff_right₀ hm0).mp
    dsimp [a] at hsq0
    nlinarith
  have hsq1' : 4 * m * v ^ 2 < 3 * (v - w) := by
    apply (mul_lt_mul_iff_right₀ hm0).mp
    have hb2 : b ^ 2 = m ^ 2 * v ^ 2 := by rw [← hmv]; ring
    dsimp [a] at hsq1
    nlinarith
  have hd : 0 < v - w := by nlinarith [mul_nonneg hm0.le (sq_nonneg w)]
  exact ⟨hd, hwsmall, hbirth, hsq0', hsq1'⟩

/-- All-parameter integer locking from the birth and high-endpoint windows. -/
theorem integer_lock (m w0 : ℝ) (ell j : ℤ) (e1 : ℝ)
    (hm : 2 ≤ m) (hw0 : 0 < w0)
    (_ha_lower : 1 / (4 * Real.pi) ≤ m * w0)
    (ha_upper : m * w0 ≤ 91 / (360 * Real.pi))
    (he1_lo : 0 ≤ e1)
    (he1_hi : e1 ≤ 4 * (3 / (10 * Real.pi * m) - w0))
    (hg0_lo : 0 ≤ -(ell : ℝ) + (j : ℝ) * (2 * w0 - 1 / 2))
    (hg0_hi : -(ell : ℝ) + (j : ℝ) * (2 * w0 - 1 / 2) ≤ 8 * m * w0 ^ 2)
    (hg1_lo : 0 ≤ e1 - (ell : ℝ) + (j : ℝ) * (2 * (3 / (10 * Real.pi * m)) - 1 / 2))
    (hg1_hi : e1 - (ell : ℝ) + (j : ℝ) * (2 * (3 / (10 * Real.pi * m)) - 1 / 2) ≤
      8 * m * (3 / (10 * Real.pi * m)) ^ 2) : ell = 0 ∧ j = 0 := by
  obtain ⟨hd, hwsmall, hbirth, hsq0, hsq1⟩ := lock_numeric_bounds m w0 hm hw0 ha_upper
  obtain ⟨hjlo, hjhi⟩ := endpoint_shift_bounds m w0 _ e1 ell j hd hsq0 hsq1
    he1_lo he1_hi hg0_lo hg0_hi hg1_lo hg1_hi
  exact birth_window_lock w0 _ ell j hw0 hwsmall hg0_lo (hg0_hi.trans_lt hbirth) rfl hjlo hjhi

/-- The crossing upper window is shorter than the nonzero Laurent period. -/
theorem crossing_window_lt_period (m w : ℝ) (hm : 2 ≤ m)
    (hw0 : 0 ≤ w) (hw1 : w ≤ 3 / (10 * Real.pi * m)) :
    0 ≤ 8 * m * w ^ 2 ∧ 8 * m * w ^ 2 < |2 * w - 1 / 2| := by
  have hm0 : 0 < m := by linarith
  have hmnonneg : 0 ≤ m := hm0.le
  have hpi := Real.pi_gt_three
  have hbound : w * (10 * Real.pi * m) ≤ 3 :=
    (le_div_iff₀ (by positivity)).mp hw1
  have hmw0 : 0 ≤ m * w := mul_nonneg hmnonneg hw0
  have hmw : m * w < 1 / 10 := by
    nlinarith [mul_nonneg hmw0 (show 0 ≤ Real.pi - 3 by linarith)]
  have hwsmall : w < 1 / 20 := by
    nlinarith [mul_nonneg (show 0 ≤ m - 2 by linarith) hw0]
  have hcost : 8 * m * w ^ 2 ≤ (4 / 5) * w := by
    nlinarith [mul_nonneg (show 0 ≤ 1 / 10 - m * w by linarith) hw0]
  constructor
  · positivity
  · rw [abs_of_neg (show 2 * w - 1 / 2 < 0 by linarith)]
    linarith

/-- Exact coefficient calculation converting the action lower bound to m / 87. -/
theorem action_coefficient_identity (m : ℝ) (hm : 0 < m) :
    (m / 87) * (8 * (3 / (10 * Real.pi * m)) ^ 2) =
      6 / (725 * Real.pi ^ 2 * m) := by
  field_simp [ne_of_gt hm, ne_of_gt Real.pi_pos]
  ring

/-- The explicit action estimate and the crossing bound give a linear bound for every m. -/
theorem linear_crossing_lower_bound (m P e : ℝ) (hm : 0 < m)
    (he_lower : 6 / (725 * Real.pi ^ 2 * m) ≤ e)
    (he_upper : e ≤ 8 * P * (3 / (10 * Real.pi * m)) ^ 2) :
    m / 87 ≤ P := by
  have hcost : 0 < 8 * (3 / (10 * Real.pi * m)) ^ 2 := by positivity
  apply (mul_le_mul_iff_left₀ hcost).mp
  calc
    (m / 87) * (8 * (3 / (10 * Real.pi * m)) ^ 2) =
        6 / (725 * Real.pi ^ 2 * m) := action_coefficient_identity m hm
    _ ≤ e := he_lower
    _ ≤ P * (8 * (3 / (10 * Real.pi * m)) ^ 2) := by nlinarith [he_upper]

/-- Natural-number version of the crossing lower bound. -/
theorem nat_ceiling_crossing_lower_bound (m e : ℝ) (P : ℕ) (hm : 0 < m)
    (he_lower : 6 / (725 * Real.pi ^ 2 * m) ≤ e)
    (he_upper : e ≤ 8 * (P : ℝ) * (3 / (10 * Real.pi * m)) ^ 2) :
    ⌈m / 87⌉₊ ≤ P := by
  exact Nat.ceil_le.mpr (linear_crossing_lower_bound m P e hm he_lower he_upper)

end KnotHolonomy






