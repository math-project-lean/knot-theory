import KnotHolonomy.DiagonalQBounds
import KnotHolonomy.IntervalInverse
import KnotHolonomy.RileyMonotonicity
import KnotHolonomy.BirthBounds
import KnotHolonomy.DiagonalPhase
import Mathlib.Topology.Algebra.Polynomial

/-!
# Inversion of the genuine diagonal Riley coordinate
The parameter below is obtained by inverting the displayed diagonal equation,
not chosen freely.  Its clamped extension outside the prescribed interval is
only a device for obtaining a function on all real arguments.
-/
namespace KnotHolonomy
open Set

lemma unitPhase_trace_mem (m : ℕ) (hm : 2 ≤ m) (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) :
    2 * Real.cos (u / (m : ℝ)) ∈ Ioc (2 * Real.cos (Real.pi / (m : ℝ))) 2 := by
  have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := by linarith
  have hlo : 0 ≤ u / (m : ℝ) := div_nonneg hu.1 hm0.le
  have hpi : Real.pi / (m : ℝ) ≤ Real.pi := div_le_self Real.pi_pos.le (by linarith)
  have hu_lt : u / (m : ℝ) < Real.pi / (m : ℝ) :=
    (div_lt_div_iff_of_pos_right hm0).2 (by linarith [hu.2, Real.two_le_pi])
  exact ⟨by linarith [Real.cos_lt_cos_of_nonneg_of_le_pi hlo hpi hu_lt],
    by linarith [Real.cos_le_one (u / (m : ℝ))]⟩

theorem diagonalQ_continuousOn (m : ℕ) (hm : 2 ≤ m) :
    ContinuousOn (diagonalQ m) (Icc (0 : ℝ) 1) := by
  have hS : Continuous (fun u : ℝ =>
      chebyshevS ((m : ℤ) - 1) (2 * Real.cos (u / (m : ℝ)))) :=
    (Polynomial.Chebyshev.S ℝ ((m : ℤ) - 1)).continuous.comp
      (continuous_const.mul (Real.continuous_cos.comp (continuous_id.div_const _)))
  apply ((Real.continuous_sin.comp (continuous_id.div_const _)).pow 2).continuousOn.add
  exact continuousOn_const.div (continuousOn_const.mul (hS.pow 2).continuousOn)
    (fun u hu => mul_ne_zero (by norm_num)
      (pow_ne_zero 2 (ne_of_gt (chebyshevS_pos_unit_phase m hm u hu))))

theorem diagonalQ_strictMonoOn (m : ℕ) (hm : 2 ≤ m) :
    StrictMonoOn (diagonalQ m) (Icc (0 : ℝ) 1) := by
  intro a ha b hb hab
  have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := by linarith
  have hd0 : 0 < 2 * (m : ℝ) := by positivity
  have hba : b / (2 * (m : ℝ)) ≤ 1 := by
    apply (div_le_iff₀ hd0).2
    linarith [hb.2]
  have haa : a / (2 * (m : ℝ)) ≤ 1 := by
    apply (div_le_iff₀ hd0).2
    linarith [ha.2]
  have hasa : 0 ≤ Real.sin (a / (2 * (m : ℝ))) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (div_nonneg ha.1 hd0.le)
      (by linarith [Real.two_le_pi])
  have has : Real.sin (a / (2 * (m : ℝ))) < Real.sin (b / (2 * (m : ℝ))) :=
    Real.strictMonoOn_sin ⟨by linarith [div_nonneg ha.1 hd0.le, Real.pi_pos],
      by linarith [Real.two_le_pi]⟩
      ⟨by linarith [div_nonneg hb.1 hd0.le, Real.pi_pos],
        by linarith [Real.two_le_pi]⟩
      ((div_lt_div_iff_of_pos_right hd0).2 hab)
  have hsq : Real.sin (a / (2 * (m : ℝ))) ^ 2 <
      Real.sin (b / (2 * (m : ℝ))) ^ 2 := pow_lt_pow_left₀ has hasa (by norm_num)
  have hcos : 2 * Real.cos (b / (m : ℝ)) ≤ 2 * Real.cos (a / (m : ℝ)) := by
    have hbdiv : b / (m : ℝ) ≤ b := div_le_self hb.1 (by linarith)
    have h := Real.cos_le_cos_of_nonneg_of_le_pi (div_nonneg ha.1 hm0.le)
      (show b / (m : ℝ) ≤ Real.pi by linarith [hb.2, Real.two_le_pi])
      ((div_le_div_iff_of_pos_right hm0).2 hab.le)
    linarith
  have hS := (chebyshevS_strictMonoOn_above_largestRoot m hm).monotoneOn
    (unitPhase_trace_mem m hm b hb) (unitPhase_trace_mem m hm a ha) hcos
  have hSa := chebyshevS_pos_unit_phase m hm a ha
  have hSb := chebyshevS_pos_unit_phase m hm b hb
  have hinv :
      1 / (4 * chebyshevS ((m : ℤ) - 1) (2 * Real.cos (a / (m : ℝ))) ^ 2) ≤
      1 / (4 * chebyshevS ((m : ℤ) - 1) (2 * Real.cos (b / (m : ℝ))) ^ 2) :=
    one_div_le_one_div_of_le (by positivity) (by nlinarith [pow_le_pow_left₀ hSb.le hS 2])
  exact add_lt_add_of_lt_of_le hsq hinv

/-- The unique unit-interval diagonal parameter, with a continuous clamped extension. -/
noncomputable def diagonalParameter (m : ℕ) (hm : 2 ≤ m) (t : ℝ) : ℝ :=
  unitIntervalInverse (diagonalQ m) (diagonalQ_continuousOn m hm)
    (diagonalQ_strictMonoOn m hm) (Real.sin t ^ 2)

theorem diagonalParameter_mem (m : ℕ) (hm : 2 ≤ m) (t : ℝ) :
    diagonalParameter m hm t ∈ Icc (0 : ℝ) 1 :=
  unitIntervalInverse_mem _ _ _ _

theorem diagonalParameter_continuous (m : ℕ) (hm : 2 ≤ m) :
    Continuous (diagonalParameter m hm) :=
  (continuous_unitIntervalInverse _ _ _).comp (Real.continuous_sin.pow 2)

lemma phase_birth_angle (m : ℝ) :
    2 * Real.pi * birthFrequency m = Real.arcsin (1 / (2 * m)) := by
  dsimp [birthFrequency]
  field_simp

lemma diagonalQ_contains_phase (m : ℕ) (hm : 2 ≤ m) (t : ℝ)
    (ht : t ∈ Icc (2 * Real.pi * birthFrequency (m : ℝ)) (3 / (5 * (m : ℝ)))) :
    Real.sin t ^ 2 ∈ Icc (diagonalQ m 0) (diagonalQ m 1) := by
  have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := by linarith
  have hx0 : (0 : ℝ) < 1 / (2 * (m : ℝ)) := by positivity
  have hx1 : (1 : ℝ) / (2 * (m : ℝ)) ≤ 1 := by
    apply (div_le_iff₀ (by positivity : 0 < 2 * (m : ℝ))).2
    linarith
  have hb0 : 0 < 2 * Real.pi * birthFrequency (m : ℝ) := by
    have := (birthFrequency_bounds hm2).1
    positivity
  have ht0 : 0 < t := lt_of_lt_of_le hb0 ht.1
  have ht1 : t ≤ (3 : ℝ) / 10 := by
    have h := (le_div_iff₀ (by positivity : 0 < 5 * (m : ℝ))).mp ht.2
    nlinarith [mul_nonneg ht0.le (show 0 ≤ (m : ℝ) - 2 by linarith)]
  have hs : 1 / (2 * (m : ℝ)) ≤ Real.sin t := by
    have h := Real.sin_le_sin_of_le_of_le_pi_div_two
      (show -(Real.pi / 2) ≤ 2 * Real.pi * birthFrequency (m : ℝ) by linarith [Real.pi_pos])
      (show t ≤ Real.pi / 2 by linarith [Real.two_le_pi]) ht.1
    rwa [phase_birth_angle, Real.sin_arcsin (by linarith) hx1] at h
  constructor
  · rw [diagonalQ_zero]
    have hid : (1 / (2 * (m : ℝ))) ^ 2 = 1 / (4 * (m : ℝ) ^ 2) := by ring
    rw [← hid]
    nlinarith
  · calc
      Real.sin t ^ 2 ≤ t ^ 2 := Real.sin_sq_le_sq
      _ ≤ (3 / (5 * (m : ℝ))) ^ 2 := pow_le_pow_left₀ ht0.le ht.2 2
      _ ≤ diagonalQ m 1 := three_fifths_sq_le_diagonalQ_one m hm

theorem diagonalQ_diagonalParameter (m : ℕ) (hm : 2 ≤ m) (t : ℝ)
    (ht : t ∈ Icc (2 * Real.pi * birthFrequency (m : ℝ)) (3 / (5 * (m : ℝ)))) :
    diagonalQ m (diagonalParameter m hm t) = Real.sin t ^ 2 :=
  apply_unitIntervalInverse _ _ _ (diagonalQ_contains_phase m hm t ht)

@[simp] theorem diagonalParameter_birth (m : ℕ) (hm : 2 ≤ m) :
    diagonalParameter m hm (2 * Real.pi * birthFrequency (m : ℝ)) = 0 := by
  have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := by linarith
  have hx : (1 : ℝ) / (2 * (m : ℝ)) ≤ 1 := by
    apply (div_le_iff₀ (by positivity : 0 < 2 * (m : ℝ))).2
    linarith
  unfold diagonalParameter
  rw [phase_birth_angle, Real.sin_arcsin (le_trans (by norm_num : (-1 : ℝ) ≤ 0) (by positivity)) hx]
  have hid : (1 / (2 * (m : ℝ))) ^ 2 = diagonalQ m 0 := by rw [diagonalQ_zero]; ring
  rw [hid]
  exact unitIntervalInverse_left _ _ _


theorem diagonalParameter_pos_terminal (m : ℕ) (hm : 2 ≤ m) (t : ℝ)
    (ht : t ∈ Icc (11 / (20 * (m : ℝ))) (3 / (5 * (m : ℝ)))) :
    0 < diagonalParameter m hm t := by
  have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := by linarith
  have hs := m_mul_sin_gt_twenty_seven_fiftieths hm2 ht.1 ht.2
  have hsin : 1 / (2 * (m : ℝ)) < Real.sin t := by
    apply (div_lt_iff₀ (by positivity : 0 < 2 * (m : ℝ))).2
    nlinarith
  have hsq : diagonalQ m 0 < Real.sin t ^ 2 := by
    rw [diagonalQ_zero]
    have hid : (1 / (2 * (m : ℝ))) ^ 2 = 1 / (4 * (m : ℝ) ^ 2) := by ring
    rw [← hid]
    exact pow_lt_pow_left₀ hsin (by positivity) (by norm_num)
  have hmem := diagonalQ_contains_phase m hm t
    ⟨le_trans (birthFrequency_phase_bound hm2) ht.1, ht.2⟩
  exact unitIntervalInverse_pos _ _ _ hsq hmem.2

end KnotHolonomy





