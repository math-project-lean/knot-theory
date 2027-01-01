import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false

namespace Knot036.Tail

open Set Filter Topology
open scoped ContDiff

/-- A cutoff that transitions from one to zero across an interval of width l. -/
def shell (t l x : ℝ) : ℝ :=
  1 - Real.smoothTransition ((x - t) / l)

theorem shell_smooth (t l : ℝ) : ContDiff ℝ ∞ (shell t l) := by
  have hArg : ContDiff ℝ ∞ (fun x : ℝ ↦ (x - t) / l) :=
    (contDiff_id.sub contDiff_const).div_const l
  have hWeight : ContDiff ℝ ∞ (fun x : ℝ ↦ Real.smoothTransition ((x - t) / l)) :=
    Real.smoothTransition.contDiff.comp hArg
  exact contDiff_const.sub hWeight

theorem shell_nonneg (t l x : ℝ) : 0 ≤ shell t l x :=
  sub_nonneg.mpr (Real.smoothTransition.le_one _)

private theorem transition_deriv_nonpos {y : ℝ} (hy : y ≤ 0) :
    deriv Real.smoothTransition y = 0 := by
  have hMin : IsLocalMin Real.smoothTransition y :=
    Filter.Eventually.of_forall fun z ↦ by
      rw [Real.smoothTransition.zero_of_nonpos hy]
      exact Real.smoothTransition.nonneg z
  rw [deriv, hMin.fderiv_eq_zero] <;> rfl

private theorem transition_deriv_ge_one {y : ℝ} (hy : 1 ≤ y) :
    deriv Real.smoothTransition y = 0 := by
  have hMax : IsLocalMax Real.smoothTransition y :=
    Filter.Eventually.of_forall fun z ↦ by
      rw [Real.smoothTransition.one_of_one_le hy]
      exact Real.smoothTransition.le_one z
  rw [deriv, hMax.fderiv_eq_zero] <;> rfl

private theorem shell_deriv_formula (t l x : ℝ) :
    deriv (shell t l) x = -(deriv Real.smoothTransition ((x - t) / l) / l) := by
  have hSmooth : ContDiff ℝ 1 Real.smoothTransition := Real.smoothTransition.contDiff
  have hArg : HasDerivAt (fun y : ℝ ↦ (y - t) / l) (1 / l) x :=
    ((hasDerivAt_id' x).sub_const t).div_const l
  have hOuter := (hSmooth.differentiable (by simp) ((x - t) / l)).hasDerivAt
  have hComp := hOuter.comp x hArg
  have hDeriv := ((hasDerivAt_const x (1 : ℝ)).sub hComp).deriv
  refine hDeriv.trans ?_
  simp only [div_eq_mul_inv,one_mul,zero_sub]

/-- The two plateaux have zero derivative, and the squared derivative is
bounded by a constant times the inverse square of the transition width. -/
theorem shell_bound :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t l x : ℝ, 0 < l →
      (x ≤ t → shell t l x = 1 ∧ deriv (shell t l) x = 0) ∧
      (t + l ≤ x → shell t l x = 0 ∧ deriv (shell t l) x = 0) ∧
      (deriv (shell t l) x) ^ 2 ≤ B / l ^ 2 := by
  have hSmooth : ContDiff ℝ 1 Real.smoothTransition := Real.smoothTransition.contDiff
  have hCont : Continuous (fun y : ℝ ↦ (deriv Real.smoothTransition y) ^ 2) :=
    hSmooth.continuous_deriv_one.pow 2
  have hCompact : IsCompact (Icc (0 : ℝ) 1) := isCompact_Icc
  obtain ⟨K, hK⟩ := hCompact.bddAbove_image hCont.continuousOn
  let B := max (0 : ℝ) K
  have hB : 0 ≤ B := le_max_left _ _
  have hUnit (y : ℝ) : (deriv Real.smoothTransition y) ^ 2 ≤ B := by
    by_cases hy0 : y ≤ 0
    · simpa [transition_deriv_nonpos hy0] using hB
    by_cases hy1 : 1 ≤ y
    · simpa [transition_deriv_ge_one hy1] using hB
    have hy : y ∈ Icc (0 : ℝ) 1 := ⟨(lt_of_not_ge hy0).le, (lt_of_not_ge hy1).le⟩
    exact (hK ⟨y, hy, rfl⟩).trans (le_max_right _ _)
  refine ⟨B, hB, fun t l x hl ↦ ⟨?_, ?_, ?_⟩⟩
  · intro hx
    have hy : (x - t) / l ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) hl.le
    exact ⟨by simp [shell, Real.smoothTransition.zero_of_nonpos hy],
      by simp [shell_deriv_formula, transition_deriv_nonpos hy]⟩
  · intro hx
    have hy : 1 ≤ (x - t) / l := (le_div_iff₀ hl).2 (by linarith)
    exact ⟨by simp [shell, Real.smoothTransition.one_of_one_le hy],
      by simp [shell_deriv_formula, transition_deriv_ge_one hy]⟩
  · rw [shell_deriv_formula, neg_sq, div_pow]
    exact div_le_div_of_nonneg_right (hUnit ((x - t) / l)) (sq_nonneg l)

#print axioms shell
#print axioms shell_smooth
#print axioms shell_nonneg
#print axioms shell_bound

end Knot036.Tail
