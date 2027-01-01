import P053E28SquareNormalization
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! Finite square normalization for actual covering native bumps.
The sum need only reach one on the selected compact set. A smooth defect
keeps the denominator positive outside that compact set. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 500000
open Set Function
open scoped Topology BigOperators ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P053E28
universe u v
variable {ι : Type u} [Fintype ι] {X : Type v}

def coverDenominator (rho : ι → X → ℝ) (x : X) : ℝ :=
  (∑ a, rho a x ^ 2) + (1 - Real.smoothTransition (∑ a, rho a x))^2

theorem coverDenominator_pos (rho : ι → X → ℝ) (x : X) :
    0 < coverDenominator rho x := by
  classical
  by_cases hzero : ∀ a, rho a x = 0
  · simp [coverDenominator, hzero, Real.smoothTransition.zero_of_nonpos (le_refl (0 : ℝ))]
  · obtain ⟨a,ha⟩ := not_forall.mp hzero
    have hpos : 0 < rho a x ^ 2 := sq_pos_of_ne_zero ha
    have hsum : rho a x ^ 2 ≤ ∑ b, rho b x ^ 2 :=
      Finset.single_le_sum (fun b _ => sq_nonneg (rho b x)) (Finset.mem_univ a)
    exact hpos.trans_le (hsum.trans (le_add_of_nonneg_right (sq_nonneg _)))

def coverNormalize (rho : ι → X → ℝ) (a : ι) (x : X) : ℝ :=
  rho a x / Real.sqrt (coverDenominator rho x)

theorem coverNormalize_tsupport [TopologicalSpace X] (rho : ι → X → ℝ) (a : ι) :
    tsupport (coverNormalize rho a) ⊆ tsupport (rho a) := by
  apply closure_mono
  intro x hx hzero
  exact hx (by simp [coverNormalize,hzero])

theorem coverNormalize_square_sum (rho : ι → X → ℝ) (x : X)
    (hone : 1 ≤ ∑ a, rho a x) : ∑ a, coverNormalize rho a x ^ 2 = 1 := by
  have hd : coverDenominator rho x = ∑ a, rho a x ^ 2 := by
    simp [coverDenominator,Real.smoothTransition.one_of_one_le hone]
  calc
    ∑ a, coverNormalize rho a x ^ 2 =
        (∑ a, rho a x ^ 2) / (Real.sqrt (coverDenominator rho x))^2 := by
      simp only [coverNormalize, div_pow, Finset.sum_div]
    _ = coverDenominator rho x / coverDenominator rho x := by
      rw [Real.sq_sqrt (coverDenominator_pos rho x).le, hd]
    _ = 1 := div_self (coverDenominator_pos rho x).ne'

section Smooth
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (rho : ι → E → ℝ) {U : Set E}

theorem coverDenominator_smooth (hrho : ∀ a, ContDiffOn ℝ ∞ (rho a) U) :
    ContDiffOn ℝ ∞ (coverDenominator rho) U := by
  apply ContDiffOn.add
  · exact ContDiffOn.sum (fun a _ => (hrho a).pow 2)
  · exact (contDiffOn_const.sub (Real.smoothTransition.contDiff.comp_contDiffOn
      (ContDiffOn.sum (fun a _ => hrho a)))).pow 2

theorem coverNormalize_smooth (hrho : ∀ a, ContDiffOn ℝ ∞ (rho a) U) (a : ι) :
    ContDiffOn ℝ ∞ (coverNormalize rho a) U :=
  (hrho a).div
    ((coverDenominator_smooth rho hrho).sqrt (fun x _ => (coverDenominator_pos rho x).ne'))
    (fun x _ => (Real.sqrt_pos.mpr (coverDenominator_pos rho x)).ne')

end Smooth
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P053E28
