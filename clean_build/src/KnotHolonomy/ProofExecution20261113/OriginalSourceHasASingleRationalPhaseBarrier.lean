import KnotHolonomy.ProofExecution20261113.PhaseWitnessCost
import Mathlib.Analysis.Real.Pi.Bounds

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set KnotHolonomy
open KnotHolonomy.Dots.Interface
open KnotHolonomy.ProofExecution20261021.SourceAlignedFloerReceivers

namespace KnotHolonomy.ProofExecution20261113.OriginalSourceHasASingleRationalPhaseBarrier

private theorem ratio_strict
    {m u theta : ℝ} (hm : 2 ≤ m) (hu : (1 : ℝ) / 3 < u)
    (hupi : u < Real.pi / 2) (htheta : 0 < theta)
    (htheta_upper : theta ≤ 3 / (5 * m)) :
    (7 : ℝ) / 80 <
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
  have hstrict : (7 : ℝ) / 80 * theta <
      (u / (2 * m)) * u * ((191 : ℝ) / 200) := by
    calc
      (7 : ℝ) / 80 * theta < 191 * u ^ 2 / (400 * m) := by
        apply (lt_div_iff₀ (by positivity)).mpr
        nlinarith [sq_nonneg (u - 1 / 3)]
      _ = (u / (2 * m)) * u * ((191 : ℝ) / 200) := by
        field_simp
        ring
  apply (lt_div_iff₀ hsinpos).mpr
  calc
    (7 : ℝ) / 80 * Real.sin theta ≤ (7 : ℝ) / 80 * theta :=
      mul_le_mul_of_nonneg_left (Real.sin_le htheta.le) (by norm_num)
    _ < (u / (2 * m)) * u * ((191 : ℝ) / 200) := hstrict
    _ ≤ Real.tan (u / (2 * m)) * Real.tan u * Real.cos theta := hnum

private theorem window_bound {m : ℝ} (hm : 2 ≤ m) (model : PhaseModel m)
    (t : ℝ) (ht : t ∈ Icc (11 / (20 * m)) (3 / (5 * m))) :
    model.beta t ≤ -(1120 / 6449 : ℝ) := by
  have hp : 0 < m := by linarith
  have ht0 : 0 < t := lt_of_lt_of_le (by positivity) ht.1
  have hu := one_third_lt_of_diagonal_relation hm ht.1 ht.2
    (model.positive_parameter t ht) (model.diagonal_relation t ht)
  by_cases h : model.u t < Real.pi / 2
  · rw [model.lower_branch t ht h]
    have ha := Real.arctan_le_arctan_iff.mpr (ratio_strict hm hu h ht0 ht.2).le
    have hb := div_one_add_sq_le_arctan (x := (7 : ℝ) / 80) (by norm_num)
    norm_num at hb
    linarith only [ha, hb]
  · linarith only [model.upper_branch t ht (le_of_not_gt h), Real.two_le_pi]

private theorem integral_lower {m : ℝ} (hm : 2 ≤ m) (model : PhaseModel m) :
    8 * (m / 87) * (2 / (21 * m)) ^ 2 < model.action (2 / (21 * m)) := by
  have hp : 0 < m := by linarith
  have hl : 11 / (20 * m) ≤ 4 * Real.pi / (21 * m) := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    linarith only [hp, mul_lt_mul_of_pos_right Real.pi_gt_d4 hp]
  have hr : 4 * Real.pi / (21 * m) ≤ 3 / (5 * m) := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    linarith only [hp, mul_lt_mul_of_pos_right Real.pi_lt_d4 hp]
  have hcont := model.continuous_phase.mono (Icc_subset_Icc le_rfl hr)
  have hb := boundaryAction_lower_of_window (c := (1120 : ℝ) / 6449)
    (birthFrequency_phase_bound hm) hl hcont
    (fun t ht => (model.phase_range t ⟨ht.1, ht.2.trans hr⟩).2)
    (fun t ht => window_bound hm model t ⟨ht.1, ht.2.trans hr⟩)
  unfold PhaseModel.action holonomyAction
  rw [show 2 * Real.pi * (2 / (21 * m)) = 4 * Real.pi / (21 * m) by ring]
  refine lt_of_lt_of_le ?_ hb
  apply (mul_lt_mul_iff_right₀ hp).mp
  have hleft : m * (8 * (m / 87) * (2 / (21 * m)) ^ 2) = 32 / (441 * 87) := by
    field_simp <;> ring
  have hright : m * (1120 / 6449 * (4 * Real.pi / (21 * m) - 11 / (20 * m)) /
      Real.pi ^ 2) = 1120 / 6449 * (4 * Real.pi / 21 - 11 / 20) / Real.pi ^ 2 := by
    field_simp <;> ring
  rw [hleft, hright]
  apply (lt_div_iff₀ (sq_pos_of_pos Real.pi_pos)).mpr
  have hpi : Real.pi < 22 / 7 := by linarith only [Real.pi_lt_d4]
  linarith only [Real.pi_gt_d4, mul_pos (sub_pos.mpr hpi)
    (show 0 < 22 / 7 + Real.pi by positivity)]

private theorem interior_bounds {m : ℝ} (hm : 2 ≤ m) :
    birthFrequency m < 2 / (21 * m) ∧ 2 / (21 * m) < 3 / (10 * Real.pi * m) ∧
    4 * (2 / (21 * m) - birthFrequency m) < 2 / (21 * m) := by
  have hp : 0 < m := by linarith
  have he : m * (2 / (21 * m)) = 2 / 21 := by field_simp <;> ring
  obtain ⟨_, hb, ha⟩ := birthFrequency_bounds hm
  refine ⟨?_, ?_, ?_⟩
  · apply (mul_lt_mul_iff_right₀ hp).mp
    rw [he]
    refine lt_of_le_of_lt ha ?_
    apply (div_lt_iff₀ (by positivity)).mpr
    linarith only [Real.pi_gt_d4]
  · apply (div_lt_div_iff₀ (by positivity) (by positivity)).mpr
    linarith only [hp, mul_lt_mul_of_pos_right Real.pi_lt_d4 hp]
  · apply (mul_lt_mul_iff_right₀ hp).mp
    have h : (1 : ℝ) / 14 < 1 / (4 * Real.pi) := by
      apply (lt_div_iff₀ (by positivity)).mpr
      linarith only [Real.pi_lt_d4]
    linarith only [he, h.trans_le hb]

theorem the_actual_source_has_its_single_rational_phase_barrier :
  ∀ (m : ℕ) (hm : 2 ≤ m),
    ∃ a : ParameterInterval m, ∃ ha : a ∈ spectralParameters m,
      let x : SourceSpectralPoint := ⟨m, hm, a, ha⟩
      (a : ℝ) = 2 / (21 * (m : ℝ)) ∧ 0 < (a : ℝ) ∧
      8 * ((m : ℝ) / 87) * (a : ℝ)^2 < x.phaseAction ∧
      x.phaseAction < (a : ℝ) := by
  intro m hm
  have hmR : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hp : (0 : ℝ) < (m : ℝ) := by linarith
  obtain ⟨hl, hr, hu⟩ := interior_bounds hmR
  let a : ParameterInterval m := ⟨2 / (21 * (m : ℝ)), hl.le, hr.le⟩
  have ha : a ∈ spectralParameters m := by
    refine ⟨hl, hr, 2 / (21 * (m : ℚ)), ?_⟩
    change ((2 / (21 * (m : ℚ)) : ℚ) : ℝ) = 2 / (21 * (m : ℝ))
    push_cast
    <;> rfl
  let model := concretePhaseModel m hm
  refine ⟨a, ha, rfl, lt_trans (birthFrequency_bounds hmR).1 hl, integral_lower hmR model, ?_⟩
  change model.action (a : ℝ) < (a : ℝ)
  have hb := holonomyAction_bounds_on (beta := model.beta)
    (w0 := birthFrequency (m : ℝ)) (hi := 3 / (10 * Real.pi * (m : ℝ)))
    (w := (a : ℝ)) a.property
    (by rw [scaled_holonomy_endpoint (m : ℝ) hp]; exact model.continuous_phase)
    (by rw [scaled_holonomy_endpoint (m : ℝ) hp]; exact model.phase_range)
  exact lt_of_le_of_lt hb.2 hu

end KnotHolonomy.ProofExecution20261113.OriginalSourceHasASingleRationalPhaseBarrier
