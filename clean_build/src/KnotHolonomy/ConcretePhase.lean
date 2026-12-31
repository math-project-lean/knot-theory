import KnotHolonomy.PhaseModel
import KnotHolonomy.DiagonalInverse
import KnotHolonomy.DiagonalRiley

/-!
# The small-angle longitude phase
The phase is the explicit arctangent expression.  The elementary constructor
below separates its real-analytic verification from construction of the
diagonal parameter.
-/

namespace KnotHolonomy
open Set

noncomputable def smallLongitudePhase (m : ℝ) (u : ℝ → ℝ) (t : ℝ) : ℝ :=
  -2 * Real.arctan
    (Real.tan (u t / (2 * m)) * Real.tan (u t) * Real.cos t / Real.sin t)

lemma smallPhase_angle_bounds {m t : ℝ} (hm : 2 ≤ m)
    (ht : t ∈ Icc (2 * Real.pi * birthFrequency m) (3 / (5 * m))) :
    0 < t ∧ t < Real.pi / 2 := by
  have hm0 : 0 < m := by linarith
  have hb := (birthFrequency_bounds hm).1
  have hp := Real.pi_gt_three
  have ht0 : 0 < t := lt_of_lt_of_le (by positivity) ht.1
  have htlim : t ≤ (3 : ℝ) / 10 := by
    have h := (le_div_iff₀ (show 0 < 5 * m by positivity)).mp ht.2
    nlinarith [mul_nonneg ht0.le (show 0 ≤ m - 2 by linarith)]
  exact ⟨ht0, by linarith⟩

lemma smallPhase_parameter_bounds {m v : ℝ} (hm : 2 ≤ m)
    (hv : v ∈ Icc (0 : ℝ) 1) :
    v < Real.pi / 2 ∧ 0 ≤ v / (2 * m) ∧ v / (2 * m) < Real.pi / 2 := by
  have hm0 : 0 < m := by linarith
  have hp := Real.pi_gt_three
  have hdiv : v / (2 * m) ≤ 1 := by
    apply (div_le_iff₀ (show 0 < 2 * m by positivity)).2
    linarith [hv.2]
  exact ⟨by linarith [hv.2], div_nonneg hv.1 (by positivity), by linarith⟩

theorem smallLongitudePhase_continuousOn {m : ℝ} (hm : 2 ≤ m) {u : ℝ → ℝ}
    (hu : ContinuousOn u (Icc (2 * Real.pi * birthFrequency m) (3 / (5 * m))))
    (hrange : ∀ t ∈ Icc (2 * Real.pi * birthFrequency m) (3 / (5 * m)),
      u t ∈ Icc (0 : ℝ) 1) :
    ContinuousOn (smallLongitudePhase m u)
      (Icc (2 * Real.pi * birthFrequency m) (3 / (5 * m))) := by
  have htanu : ContinuousOn (fun t => Real.tan (u t))
      (Icc (2 * Real.pi * birthFrequency m) (3 / (5 * m))) := by
    apply Real.continuousOn_tan_Ioo.comp hu
    intro t ht
    have hv := hrange t ht
    have hp := smallPhase_parameter_bounds hm hv
    exact ⟨by linarith [hv.1, Real.pi_pos], hp.1⟩
  have htand : ContinuousOn (fun t => Real.tan (u t / (2 * m)))
      (Icc (2 * Real.pi * birthFrequency m) (3 / (5 * m))) := by
    apply Real.continuousOn_tan_Ioo.comp (hu.div_const _)
    intro t ht
    have hp := smallPhase_parameter_bounds hm (hrange t ht)
    exact ⟨by linarith [Real.pi_pos], hp.2.2⟩
  have hc := ((htand.mul htanu).mul Real.continuous_cos.continuousOn).div
    Real.continuous_sin.continuousOn (fun t ht => by
      have h := smallPhase_angle_bounds hm ht
      exact ne_of_gt (Real.sin_pos_of_pos_of_lt_pi h.1 (by linarith [Real.pi_pos])))
  exact continuousOn_const.mul (Real.continuous_arctan.comp_continuousOn hc)

theorem smallLongitudePhase_range {m : ℝ} (hm : 2 ≤ m) {u : ℝ → ℝ} {t : ℝ}
    (ht : t ∈ Icc (2 * Real.pi * birthFrequency m) (3 / (5 * m)))
    (hu : u t ∈ Icc (0 : ℝ) 1) :
    -2 * Real.pi ≤ smallLongitudePhase m u t ∧ smallLongitudePhase m u t ≤ 0 := by
  have hv := smallPhase_parameter_bounds hm hu
  have ha := smallPhase_angle_bounds hm ht
  have hc : 0 ≤ Real.cos t :=
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], ha.2⟩).le
  have hs : 0 ≤ Real.sin t :=
    (Real.sin_pos_of_pos_of_lt_pi ha.1 (by linarith [Real.pi_pos])).le
  have harg : 0 ≤ Real.tan (u t / (2 * m)) * Real.tan (u t) *
      Real.cos t / Real.sin t :=
    div_nonneg (mul_nonneg (mul_nonneg
      (Real.tan_nonneg_of_nonneg_of_le_pi_div_two hv.2.1 hv.2.2.le)
      (Real.tan_nonneg_of_nonneg_of_le_pi_div_two hu.1 hv.1.le)) hc) hs
  have hlo := Real.arctan_nonneg.mpr harg
  have hhi := Real.arctan_lt_pi_div_two
    (Real.tan (u t / (2 * m)) * Real.tan (u t) * Real.cos t / Real.sin t)
  dsimp [smallLongitudePhase]
  constructor <;> linarith [Real.pi_pos]

/-- Elementary packaging: all parameter hypotheses are explicit here. -/
noncomputable def phaseModelOfSmallParameter (m : ℝ) (hm : 2 ≤ m) (u : ℝ → ℝ)
    (hu : ContinuousOn u (Icc (2 * Real.pi * birthFrequency m) (3 / (5 * m))))
    (hrange : ∀ t ∈ Icc (2 * Real.pi * birthFrequency m) (3 / (5 * m)),
      u t ∈ Icc (0 : ℝ) 1)
    (hpos : ∀ t ∈ Icc (11 / (20 * m)) (3 / (5 * m)), 0 < u t)
    (hdiag : ∀ t ∈ Icc (11 / (20 * m)) (3 / (5 * m)),
      Real.sin t ^ 2 = Real.sin (u t / (2 * m)) ^ 2 +
        Real.sin (u t / m) ^ 2 / (4 * Real.sin (u t) ^ 2)) : PhaseModel m where
  beta := smallLongitudePhase m u
  u := u
  continuous_phase := smallLongitudePhase_continuousOn hm hu hrange
  phase_range := fun t ht => smallLongitudePhase_range hm ht (hrange t ht)
  positive_parameter := hpos
  diagonal_relation := hdiag
  lower_branch := by intros; rfl
  upper_branch := by
    intro t ht hhigh
    have hb := birthFrequency_phase_bound hm
    have hlt := (smallPhase_parameter_bounds hm
      (hrange t ⟨le_trans hb ht.1, ht.2⟩)).1
    exact False.elim (not_lt_of_ge hhigh hlt)


theorem smallLongitudeArgument_nonneg {m : ℝ} (hm : 2 ≤ m) {u : ℝ → ℝ} {t : ℝ}
    (ht : t ∈ Icc (2 * Real.pi * birthFrequency m) (3 / (5 * m)))
    (hu : u t ∈ Icc (0 : ℝ) 1) :
    0 ≤ Real.tan (u t / (2 * m)) * Real.tan (u t) * Real.cos t / Real.sin t := by
  have hv := smallPhase_parameter_bounds hm hu
  have ha := smallPhase_angle_bounds hm ht
  apply div_nonneg
  · apply mul_nonneg
    · exact mul_nonneg
        (Real.tan_nonneg_of_nonneg_of_le_pi_div_two hv.2.1 hv.2.2.le)
        (Real.tan_nonneg_of_nonneg_of_le_pi_div_two hu.1 hv.1.le)
    · exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], ha.2⟩).le
  · exact (Real.sin_pos_of_pos_of_lt_pi ha.1 (by linarith [Real.pi_pos])).le

theorem smallLongitudeDenominator_pos {m : ℝ} (hm : 2 ≤ m) {u : ℝ → ℝ} {t : ℝ}
    (ht : t ∈ Icc (2 * Real.pi * birthFrequency m) (3 / (5 * m)))
    (hu : u t ∈ Icc (0 : ℝ) 1) :
    0 < 2 * Real.cos (u t) * Real.sin t := by
  have hv := smallPhase_parameter_bounds hm hu
  have ha := smallPhase_angle_bounds hm ht
  have hc : 0 < Real.cos (u t) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hu.1, Real.pi_pos], hv.1⟩
  have hs : 0 < Real.sin t := Real.sin_pos_of_pos_of_lt_pi ha.1 (by linarith [Real.pi_pos])
  positivity


/-- An actual phase model obtained by inverting the diagonal Riley coordinate.
Only the natural-number condition `2 ≤ m` is an input. -/
noncomputable def concretePhaseModel (m : ℕ) (hm : 2 ≤ m) : PhaseModel (m : ℝ) :=
  phaseModelOfSmallParameter (m : ℝ) (by exact_mod_cast hm) (diagonalParameter m hm)
    (diagonalParameter_continuous m hm).continuousOn
    (fun t _ => diagonalParameter_mem m hm t)
    (diagonalParameter_pos_terminal m hm)
    (by
      intro t ht
      have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
      exact diagonal_trig_of_q m hm (diagonalParameter m hm t) t
        (diagonalParameter_mem m hm t) (diagonalParameter_pos_terminal m hm t ht)
        (diagonalQ_diagonalParameter m hm t
          ⟨le_trans (birthFrequency_phase_bound hm2) ht.1, ht.2⟩))

@[simp] theorem concretePhaseModel_u (m : ℕ) (hm : 2 ≤ m) :
    (concretePhaseModel m hm).u = diagonalParameter m hm := rfl

@[simp] theorem concretePhaseModel_beta (m : ℕ) (hm : 2 ≤ m) :
    (concretePhaseModel m hm).beta = smallLongitudePhase (m : ℝ) (diagonalParameter m hm) := rfl

@[simp] theorem concretePhaseModel_birth (m : ℕ) (hm : 2 ≤ m) :
    (concretePhaseModel m hm).beta (2 * Real.pi * birthFrequency (m : ℝ)) = 0 := by
  simp [concretePhaseModel_beta, smallLongitudePhase]

/-- The parameter of the model is a full Riley root throughout the phase interval. -/
theorem concretePhaseModel_riley_root (m : ℕ) (hm : 2 ≤ m) (t : ℝ)
    (ht : t ∈ Icc (2 * Real.pi * birthFrequency (m : ℝ)) (3 / (5 * (m : ℝ)))) :
    rileyF (m : ℤ) (4 * Real.cos t ^ 2)
      (2 * Real.cos ((concretePhaseModel m hm).u t / (m : ℝ))) = 0 :=
  rileyF_eq_zero_of_q m hm (diagonalParameter m hm t) t
    (diagonalParameter_mem m hm t) (diagonalQ_diagonalParameter m hm t ht)

/-- In particular the previously conditional phase-model input is inhabited
for every natural parameter in the stated range. -/
theorem phaseModel_nonempty (m : ℕ) (hm : 2 ≤ m) : Nonempty (PhaseModel (m : ℝ)) :=
  ⟨concretePhaseModel m hm⟩

end KnotHolonomy



