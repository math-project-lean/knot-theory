import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Function Filter MeasureTheory
open scoped Topology ContDiff BigOperators ENNReal
set_option maxRecDepth 4096
set_option maxHeartbeats 4500000

namespace KnotHolonomy.ProofExecution20261113.OriginalRightPrimitivesOfCompactTestsHaveControlledHeightJets

theorem the_right_primitive_of_every_smooth_end_test_has_its_constant_core_and_bounded_first_jet :
  ∀ g : ℝ → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g → tsupport g ⊆ Ioi 2 →
    let φ := fun t : ℝ => ∫ s in Ioi t, g s
    ContDiff ℝ ∞ φ ∧ (∀ t, HasDerivAt φ (-g t) t) ∧
    (∀ t ≤ 2, φ t = ∫ s, g s) ∧
    ∃ (R M : ℝ), 2 < R ∧ 0 ≤ M ∧ (∀ t, R ≤ t → φ t = 0) ∧
      (∀ t, |φ t| ≤ M) ∧ ∀ t, |g t| ≤ M := by
  intro g hg hc hs φ
  have hi : Integrable g volume := hg.continuous.integrable_of_hasCompactSupport hc
  have heq : φ = fun t : ℝ => (∫ s in t..(0 : ℝ), g s) + ∫ s in Ioi (0 : ℝ), g s := by
    funext t
    exact (intervalIntegral.integral_interval_add_Ioi (a := t) (b := 0)
      hi.integrableOn hi.integrableOn).symm
  have hd : ∀ t, HasDerivAt φ (-g t) t := by
    intro t
    rw [heq]
    exact (intervalIntegral.integral_hasDerivAt_left
      (hg.continuous.intervalIntegrable t 0)
      hg.continuous.aestronglyMeasurable.stronglyMeasurableAtFilter
      hg.continuous.continuousAt).add_const (∫ s in Ioi (0 : ℝ), g s)
  refine ⟨?_, hd, ?_, ?_⟩
  · refine contDiff_infty_iff_deriv.mpr ⟨fun t => (hd t).differentiableAt, ?_⟩
    have hder : deriv φ = fun t => -g t := funext fun t => (hd t).deriv
    rw [hder]
    exact hg.neg
  · intro t ht
    change (∫ s in Ioi t, g s) = ∫ s, g s
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    exact image_eq_zero_of_notMem_tsupport fun h => hx (lt_of_le_of_lt ht (hs h))
  · have hK : IsCompact (tsupport g) := hc
    obtain ⟨R, hR⟩ := hK.bddAbove
    obtain ⟨B, hB⟩ := (hK.image hg.continuous.abs).bddAbove
    let C := ∫ x, ‖g x‖
    refine ⟨max 3 R, max C (max 0 B), lt_of_lt_of_le (by norm_num : (2 : ℝ) < 3) (le_max_left 3 R),
      (le_max_left _ _).trans (le_max_right _ _), ?_, ?_, ?_⟩
    · intro t ht
      change (∫ s in Ioi t, g s) = 0
      apply setIntegral_eq_zero_of_forall_eq_zero
      intro x hx
      apply image_eq_zero_of_notMem_tsupport
      intro h
      exact (not_lt_of_ge (((hR h).trans (le_max_right _ _)).trans ht)) hx
    · intro t
      rw [← Real.norm_eq_abs]
      calc
        ‖φ t‖ ≤ ∫ x in Ioi t, ‖g x‖ := norm_integral_le_integral_norm (μ := volume.restrict (Ioi t)) g
        _ ≤ C := setIntegral_le_integral (s := Ioi t) hi.norm
          (Eventually.of_forall fun x => norm_nonneg (g x))
        _ ≤ _ := le_max_left _ _
    · intro t
      apply le_trans _ (le_max_right _ _)
      by_cases ht : t ∈ tsupport g
      · exact (hB (mem_image_of_mem _ ht)).trans (le_max_right _ _)
      · rw [image_eq_zero_of_notMem_tsupport ht, abs_zero]
        exact le_max_left _ _

end KnotHolonomy.ProofExecution20261113.OriginalRightPrimitivesOfCompactTestsHaveControlledHeightJets
