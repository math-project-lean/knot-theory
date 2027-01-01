import HSPair

namespace Knot036.ShortIndex

open ContinuousLinearMap
open scoped RealInnerProductSpace BigOperators InnerProductSpace

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false

variable {ι H K : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]

theorem HSBound.opNorm {e : HilbertBasis ι ℝ H} {A : H →L[ℝ] K} {a : ℝ}
    (h : HSBound e A a) : ‖A‖ ≤ a := by
  have hAdjoint : ‖adjoint A‖ ≤ a := by
    apply (adjoint A).opNorm_le_bound h.1
    intro y
    have hCoeff := coeff_sq e (adjoint A y)
    have hTerm (i : ι) : ⟪adjoint A y, e i⟫_ℝ ^ 2 ≤ ‖y‖ ^ 2 * ‖A (e i)‖ ^ 2 := by
      rw [adjoint_inner_left, ← mul_pow, ← sq_abs (⟪y, A (e i)⟫_ℝ)]
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm y (A (e i))) 2
    have hMajorant := h.2.1.mul_left (‖y‖ ^ 2)
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg h.1 (norm_nonneg _))).mp
    calc
      ‖adjoint A y‖ ^ 2 = ∑' i, ⟪adjoint A y, e i⟫_ℝ ^ 2 := hCoeff.tsum_eq.symm
      _ ≤ ∑' i, ‖y‖ ^ 2 * ‖A (e i)‖ ^ 2 :=
        hCoeff.summable.tsum_le_tsum hTerm hMajorant
      _ = ‖y‖ ^ 2 * (∑' i, ‖A (e i)‖ ^ 2) := tsum_mul_left
      _ ≤ ‖y‖ ^ 2 * a ^ 2 := mul_le_mul_of_nonneg_left h.2.2 (sq_nonneg _)
      _ = (a * ‖y‖) ^ 2 := by ring
  simpa only [LinearIsometryEquiv.norm_map] using hAdjoint

theorem HSBound.square_error {e : HilbertBasis ι ℝ H} {A : H →L[ℝ] H} {a b : ℝ}
    (hA : HSBound e A a) (hB : HSBound e (A - ContinuousLinearMap.adjoint A) b) :
    |tr e (A.comp A) - (∑' i, ‖A (e i)‖ ^ 2)| ≤ a * b := by
  have hDiag (i : ι) : diag e ((A - adjoint A).comp A) i =
      diag e (A.comp A) i - ‖A (e i)‖ ^ 2 := by
    simp only [diag, ContinuousLinearMap.comp_apply, ContinuousLinearMap.sub_apply,
      inner_sub_left, adjoint_inner_left, real_inner_self_eq_norm_sq]
  have hDiff := (pair hA hA).1.sub hA.2.1.hasSum
  have hTrace : tr e ((A - adjoint A).comp A) =
      tr e (A.comp A) - (∑' i, ‖A (e i)‖ ^ 2) := by
    calc
      tr e ((A - adjoint A).comp A) = ∑' i, (diag e (A.comp A) i - ‖A (e i)‖ ^ 2) :=
        tsum_congr hDiag
      _ = _ := hDiff.tsum_eq
  rw [← hTrace]
  exact (pair hA hB).2.2

theorem trace_adjoint_sq (e : HilbertBasis ι ℝ H) (A : H →L[ℝ] H) :
    tr e ((ContinuousLinearMap.adjoint A).comp (ContinuousLinearMap.adjoint A)) =
      tr e (A.comp A) := by
  unfold tr
  apply tsum_congr
  intro i
  simp only [diag, ContinuousLinearMap.comp_apply]
  calc
    ⟪adjoint A (adjoint A (e i)), e i⟫_ℝ = ⟪adjoint A (e i), A (e i)⟫_ℝ :=
      adjoint_inner_left A (e i) (adjoint A (e i))
    _ = ⟪A (e i), adjoint A (e i)⟫_ℝ := real_inner_comm _ _
    _ = ⟪A (A (e i)), e i⟫_ℝ := adjoint_inner_right A (A (e i)) (e i)

#print axioms HSBound.opNorm
#print axioms HSBound.square_error
#print axioms trace_adjoint_sq

end Knot036.ShortIndex
