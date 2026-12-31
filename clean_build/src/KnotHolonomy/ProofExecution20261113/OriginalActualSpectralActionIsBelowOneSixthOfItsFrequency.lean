import KnotHolonomy.ProofExecution20261113.OriginalConcreteDiagonalOnTheBirthIntervalHasQuarterTurnLongitude
import KnotHolonomy.ProofExecution20261021.SourceAlignedFloerReceivers
import KnotHolonomy.ActionContinuity
import Mathlib.Analysis.Real.Pi.Bounds

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 4000000
open Set
open scoped Interval
open KnotHolonomy.ProofExecution20261021.SourceAlignedFloerReceivers
open KnotHolonomy.ProofExecution20261113.OriginalConcreteDiagonalOnTheBirthIntervalHasQuarterTurnLongitude

namespace KnotHolonomy.ProofExecution20261113.OriginalActualSpectralActionIsBelowOneSixthOfItsFrequency

private theorem frequency_angles {m : ℝ} (hm : 2 ≤ m) :
    2 * Real.pi * birthFrequency m ≤ 2 * Real.pi * (2 / (21 * m)) ∧
    2 * Real.pi * (2 / (21 * m)) ≤ 3 / (5 * m) := by
  have hm0 : 0 < m := by linarith
  have hscaled : 2 * Real.pi * (2 / (21 * m)) = (4 * Real.pi / 21) / m := by
    ring
  rw [hscaled]
  constructor
  · refine (birthFrequency_phase_bound hm).trans ?_
    rw [show 11 / (20 * m) = (11 / 20) / m by ring]
    exact div_le_div_of_nonneg_right (by linarith [Real.pi_gt_three]) hm0.le
  · rw [show 3 / (5 * m) = (3 / 5) / m by ring]
    exact div_le_div_of_nonneg_right (by linarith [Real.pi_lt_d2]) hm0.le

private theorem birth_saves_five_sixths {m : ℝ} (hm : 2 ≤ m) :
    2 / (21 * m) - birthFrequency m < 2 / (21 * m) / 6 := by
  have hm0 : 0 < m := by linarith
  have hpi : (5 : ℝ) / 63 < 1 / (4 * Real.pi) := by
    apply (lt_div_iff₀ (show 0 < 4 * Real.pi by positivity)).mpr
    linarith [Real.pi_lt_d2]
  have hbirth := hpi.trans_le (birthFrequency_bounds hm).2.1
  have hfreq : m * (2 / (21 * m)) = 2 / 21 := by
    field_simp
  refine lt_of_mul_lt_mul_left ?_ hm0.le
  rw [mul_sub, ← mul_div_assoc m (2 / (21 * m)) 6, hfreq]
  linarith only [hbirth]

private theorem integrate_quarter_turn {beta : ℝ → ℝ} {w₀ w : ℝ}
    (hab : 2 * Real.pi * w₀ ≤ 2 * Real.pi * w)
    (hcont : ContinuousOn beta (Icc (2 * Real.pi * w₀) (2 * Real.pi * w)))
    (hlo : ∀ t ∈ Icc (2 * Real.pi * w₀) (2 * Real.pi * w),
      -(Real.pi / 2) ≤ beta t) :
    holonomyAction beta w₀ w ≤ w - w₀ := by
  let a := 2 * Real.pi * w₀
  let b := 2 * Real.pi * w
  have hint : IntervalIntegrable beta MeasureTheory.volume a b :=
    hcont.intervalIntegrable_of_Icc hab
  have hbound : (b - a) * (-(Real.pi / 2)) ≤ ∫ t in a..b, beta t := by
    have h := intervalIntegral.integral_mono_on hab
      (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => -(Real.pi / 2))
        MeasureTheory.volume a b) hint hlo
    simpa only [intervalIntegral.integral_const, smul_eq_mul] using h
  have hformula : holonomyAction beta w₀ w = -(∫ t in a..b, beta t) / Real.pi ^ 2 := by
    change boundaryAction beta a b = _
    unfold boundaryAction
    ring
  rw [hformula]
  apply (div_le_iff₀ (sq_pos_of_pos Real.pi_pos)).mpr
  calc
    _ ≤ -((b - a) * (-(Real.pi / 2))) := neg_le_neg hbound
    _ = (w - w₀) * Real.pi ^ 2 := by
      dsimp [a, b]
      ring

theorem the_actual_spectral_action_is_below_one_sixth_of_its_frequency :
    ∀ (x : SourceSpectralPoint), let freq : ℝ := x.parameter;
      freq = 2 / (21 * (x.m : ℝ)) → x.phaseAction < freq / 6 := by
  intro x freq heq
  have hm : (2 : ℝ) ≤ x.m := by exact_mod_cast x.hm
  change (concretePhaseModel x.m x.hm).action freq < freq / 6
  rw [heq]
  obtain ⟨hab, htop⟩ := frequency_angles hm
  refine lt_of_le_of_lt ?_ (birth_saves_five_sixths hm)
  unfold PhaseModel.action
  apply integrate_quarter_turn hab
  · exact (concretePhaseModel x.m x.hm).continuous_phase.mono
      (fun _ ht => ⟨ht.1, ht.2.trans htop⟩)
  · intro t ht
    exact (one_concrete_diagonal_on_the_birth_interval_has_quarter_turn_longitude
      x.m x.hm t ⟨ht.1, ht.2.trans htop⟩).1

private theorem checkedExpected :
  ∀ (x : SourceSpectralPoint), let freq : ℝ := x.parameter;
      freq = 2 / (21 * (x.m : ℝ)) → x.phaseAction < freq / 6 := the_actual_spectral_action_is_below_one_sixth_of_its_frequency

end KnotHolonomy.ProofExecution20261113.OriginalActualSpectralActionIsBelowOneSixthOfItsFrequency
