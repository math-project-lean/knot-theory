import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.Positivity

/-!
# Conditional arithmetic selection at a birth-normalized grading

This module verifies only the integer exclusion at the end of manuscript
Proposition 6.2. The grading congruence and bound, the action-coset identity,
and the bounds on the action and spectral value are explicit inputs. In
particular, this module does not identify any abstract scalar with an actual
knot invariant, establish an analytic index theorem, or construct a rank-one
Floer complex. The final theorem is universal in the real scalars and integer
labels and derives its chamber estimates from `Real.pi_gt_three`.
-/

namespace KnotHolonomy

/-- Elementary chamber estimates for every natural `m >= 2` and positive
real parameter below the stated pi-dependent endpoint. These are scalar
inequalities; no geometric or analytic interpretation is asserted. -/
theorem birth_selection_chamber_estimates
    {m : ℕ} {ω : ℝ} (hm : 2 ≤ m) (hω : 0 < ω)
    (hupper : ω ≤ 3 / (10 * Real.pi * (m : ℝ))) :
    ω < 1 / 20 ∧
    8 * (m : ℝ) * ω ^ 2 < 1 / 25 ∧
    8 * (m : ℝ) * ω ^ 2 < 4 * ω ∧
    2 * ω - 1 / 2 < -(2 / 5 : ℝ) ∧
    2 * (m : ℝ) * ω < 1 := by
  have hmr : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hmpos : 0 < (m : ℝ) := by linarith
  have hmwpos : 0 < (m : ℝ) * ω := mul_pos hmpos hω
  have hden : 0 < 10 * Real.pi * (m : ℝ) := by positivity
  have hupper' := (le_div_iff₀ hden).mp hupper
  have hpi := mul_lt_mul_of_pos_right Real.pi_gt_three hmwpos
  have hmw : (m : ℝ) * ω < 1 / 10 := by nlinarith [hupper', hpi]
  have htwoω := mul_le_mul_of_nonneg_right hmr hω.le
  have hωsmall : ω < 1 / 20 := by linarith
  have hproduct : ((m : ℝ) * ω) * ω < (1 / 10 : ℝ) * (1 / 20) := by
    calc
      ((m : ℝ) * ω) * ω < (1 / 10 : ℝ) * ω :=
        mul_lt_mul_of_pos_right hmw hω
      _ < (1 / 10 : ℝ) * (1 / 20) :=
        mul_lt_mul_of_pos_left hωsmall (by norm_num)
  have hBsmall : 8 * (m : ℝ) * ω ^ 2 < 1 / 25 := by nlinarith [hproduct]
  have htwomω : 2 * (m : ℝ) * ω < 1 := by linarith
  have hBfourω : 8 * (m : ℝ) * ω ^ 2 < 4 * ω := by
    have h := mul_lt_mul_of_pos_right htwomω (show 0 < 4 * ω by linarith)
    nlinarith [h]
  exact ⟨hωsmall, hBsmall, hBfourω, by linarith, htwomω⟩

/-- Universal scalar integer exclusion. The grade and coset equalities and
all action bounds are conditional inputs, not claims about an actual knot or
an actual Floer complex. The three scalar smallness inequalities are enough
to exclude every integer label, including the exceptional `ell = -1, j = 2`.
The strict positivity of `ω` is essential at that exceptional case. -/
theorem birth_grade_selection_of_scalar_bounds
    {g ell j : ℤ} {ω e Γ B : ℝ}
    (hgrade : g = 1 + 4 * ell) (hglo : -3 ≤ g) (hghi : g ≤ 3)
    (hcoset : Γ = e - (ell : ℝ) + (j : ℝ) * (2 * ω - 1 / 2))
    (hΓlo : 0 ≤ Γ) (hΓhi : Γ ≤ B) (helo : 0 ≤ e) (hehi : e ≤ 4 * ω)
    (hω : 0 < ω) (hωsmall : ω < 1 / 20)
    (hBsmall : B < 1 / 25) (hBfourω : B < 4 * ω) :
    ell = 0 ∧ j = 0 ∧ g = 1 ∧ Γ = e := by
  have heta : 2 * ω - 1 / 2 < 0 := by linarith
  have hellCases : ell = -1 ∨ ell = 0 := by omega
  rcases hellCases with hell | hell
  · exfalso
    norm_num [hell] at hcoset
    by_cases hjone : j ≤ 1
    · have hjone' : (j : ℝ) ≤ 1 := by exact_mod_cast hjone
      have hproduct := mul_le_mul_of_nonpos_right hjone' heta.le
      nlinarith [hproduct]
    · by_cases hjtwo : j = 2
      · norm_num [hjtwo] at hcoset
        linarith
      · have hjthree : 3 ≤ j := by omega
        have hjthree' : (3 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hjthree
        have hproduct := mul_le_mul_of_nonpos_right hjthree' heta.le
        nlinarith [hproduct]
  · have hjzero : j = 0 := by
      by_contra hjzero
      have hjCases : j ≤ -1 ∨ 1 ≤ j := by omega
      norm_num [hell] at hcoset
      rcases hjCases with hjnegative | hjpositive
      · have hjnegative' : (j : ℝ) ≤ -1 := by exact_mod_cast hjnegative
        have hproduct := mul_le_mul_of_nonpos_right hjnegative' heta.le
        nlinarith [hproduct]
      · have hjpositive' : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hjpositive
        have hproduct := mul_le_mul_of_nonpos_right hjpositive' heta.le
        nlinarith [hproduct]
    refine ⟨hell, hjzero, ?_, ?_⟩
    · omega
    · simpa [hell, hjzero] using hcoset

/-- Conditional arithmetic conclusion of manuscript Proposition 6.2 for
all real `ω`, not only rational ones. For any natural `m >= 2`, the exact
pi-dependent chamber bound discharges every scalar exclusion estimate.
The analytic grading bound, rank-one action-coset formula, and action bounds
remain explicit hypotheses; this theorem does not establish those inputs. -/
theorem birth_grade_selection_of_chamber_bound
    {m : ℕ} {g ell j : ℤ} {ω e Γ : ℝ}
    (hm : 2 ≤ m) (hω : 0 < ω)
    (hupper : ω ≤ 3 / (10 * Real.pi * (m : ℝ)))
    (hgrade : g = 1 + 4 * ell) (hglo : -3 ≤ g) (hghi : g ≤ 3)
    (hcoset : Γ = e - (ell : ℝ) + (j : ℝ) * (2 * ω - 1 / 2))
    (hΓlo : 0 ≤ Γ) (hΓhi : Γ ≤ 8 * (m : ℝ) * ω ^ 2)
    (helo : 0 ≤ e) (hehi : e ≤ 4 * ω) :
    ell = 0 ∧ j = 0 ∧ g = 1 ∧ Γ = e := by
  obtain ⟨hωsmall, hBsmall, hBfourω, _, _⟩ :=
    birth_selection_chamber_estimates hm hω hupper
  exact birth_grade_selection_of_scalar_bounds hgrade hglo hghi hcoset
    hΓlo hΓhi helo hehi hω hωsmall hBsmall hBfourω

end KnotHolonomy

