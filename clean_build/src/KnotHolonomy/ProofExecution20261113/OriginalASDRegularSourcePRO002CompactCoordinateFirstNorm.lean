import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Normed.Group.Bounded

noncomputable section
open Set Function
open scoped Topology ContDiff BigOperators
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 200000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002CompactCoordinateFirstNorm

/-- A fixed smooth coordinate change controls the value and all four first
derivatives on a compact chart, uniformly in the returned smooth field.
This analytic helper supplies no native-domain or measurability premise. -/
theorem same_compact_smooth_coordinate_change_bounds_its_first_jet
    {E F H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    (A : E → F →L[ℝ] H) (U K : Set E) (hU : IsOpen U) (hK : IsCompact K)
    (hKU : K ⊆ U) (hA : ContDiffOn ℝ ∞ A U) (d : Fin 4 → E) :
    ∃ C : ℝ, 0 < C ∧ ∀ (f : E → F), ContDiffOn ℝ ∞ f U →
      ∀ z ∈ K,
        ‖A z (f z)‖ + ∑ j : Fin 4,
          ‖fderiv ℝ (fun w => A w (f w)) z (d j)‖ ≤
        C * (‖f z‖ + ∑ j : Fin 4, ‖fderiv ℝ f z (d j)‖) := by
  obtain ⟨A0,hA0⟩ := hK.exists_bound_of_continuousOn (hA.continuousOn.mono hKU)
  obtain ⟨D0,hD0⟩ := hK.exists_bound_of_continuousOn
    ((hA.continuousOn_fderiv_of_isOpen hU (by simp)).mono hKU)
  let D := ∑ j : Fin 4, ‖d j‖
  have hD : 0 ≤ D := Finset.sum_nonneg fun j _ => norm_nonneg (d j)
  let C := 1 + |A0| + |D0| * D
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C,hC,?_⟩
  intro f hf z hz
  have hAz : DifferentiableAt ℝ A z :=
    (hA.differentiableOn (by simp) z (hKU hz)).differentiableAt (hU.mem_nhds (hKU hz))
  have hfz : DifferentiableAt ℝ f z :=
    (hf.differentiableOn (by simp) z (hKU hz)).differentiableAt (hU.mem_nhds (hKU hz))
  have hAp (v : F) : ‖A z v‖ ≤ |A0| * ‖v‖ :=
    (A z).le_opNorm v |>.trans
      (mul_le_mul_of_nonneg_right ((hA0 z hz).trans (le_abs_self A0)) (norm_nonneg v))
  have hDp (w : E) (v : F) : ‖fderiv ℝ A z w v‖ ≤ |D0| * ‖w‖ * ‖v‖ := by
    calc
      _ ≤ ‖fderiv ℝ A z w‖ * ‖v‖ := (fderiv ℝ A z w).le_opNorm v
      _ ≤ (‖fderiv ℝ A z‖ * ‖w‖) * ‖v‖ :=
        mul_le_mul_of_nonneg_right ((fderiv ℝ A z).le_opNorm w) (norm_nonneg v)
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right ((hD0 z hz).trans (le_abs_self D0)) (norm_nonneg w))
          (norm_nonneg v)
  have hFirst (j : Fin 4) :
      ‖fderiv ℝ (fun w => A w (f w)) z (d j)‖ ≤
        |A0| * ‖fderiv ℝ f z (d j)‖ + |D0| * ‖d j‖ * ‖f z‖ := by
    rw [fderiv_clm_apply hAz hfz]
    change ‖A z (fderiv ℝ f z (d j)) + fderiv ℝ A z (d j) (f z)‖ ≤ _
    exact (norm_add_le _ _).trans (add_le_add (hAp _) (hDp _ _))
  have hs : 0 ≤ ∑ j : Fin 4, ‖fderiv ℝ f z (d j)‖ :=
    Finset.sum_nonneg fun j _ => norm_nonneg _
  calc
    _ ≤ |A0| * ‖f z‖ + ∑ j : Fin 4,
        (|A0| * ‖fderiv ℝ f z (d j)‖ + |D0| * ‖d j‖ * ‖f z‖) :=
      add_le_add (hAp _) (Finset.sum_le_sum fun j _ => hFirst j)
    _ = |A0| * ‖f z‖ +
        (|A0| * (∑ j : Fin 4, ‖fderiv ℝ f z (d j)‖) + |D0| * D * ‖f z‖) := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum]
    _ ≤ _ := by
      dsimp only [C]
      nlinarith [norm_nonneg (f z), mul_nonneg (mul_nonneg (abs_nonneg D0) hD) hs]

end KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002CompactCoordinateFirstNorm
