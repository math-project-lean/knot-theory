import KnotHolonomy.ProofExecution20261113.OriginalASDRelativeAbsoluteSummationPreservesItsAllowedSpace

noncomputable section
open Set Filter Function
open scoped _root_.Topology BigOperators

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 8192

namespace KnotHolonomy.ProofExecution20261113.OriginalASDRelativeAbsolutePerturbationsHaveUniformTails
universe u v

/-- When the operator norms of the relative parameter coefficient maps are summable,
the published AGY107 finite-prefix operators converge in operator norm to the full extension
with explicit tail norm bounds and uniform detector error bounds on every parameter ball. -/
theorem absolute_relative_perturbations_converge_in_operator_norm_with_exact_detector_tails :
∀ (P : Type u) [NormedAddCommGroup P] [NormedSpace ℝ P]
    (Y : Type v) [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (allowed : Submodule ℝ Y)
    (atom : ℕ → Y) (coeff : ℕ → P →L[ℝ] ℝ) (B : ℝ),
  IsClosed (allowed : Set Y) → 0 ≤ B →
  (∀ n, atom n ∈ allowed ∧ ‖atom n‖ ≤ B) →
  Summable (fun n => ‖coeff n‖) →
  ∃ (extension : P →L[ℝ] Y) (finite : ℕ → P →L[ℝ] Y),
    ‖extension‖ ≤ B * (∑' n, ‖coeff n‖) ∧
    (∀ p : P, HasSum (fun n => coeff n p • atom n) (extension p) ∧ extension p ∈ allowed) ∧
    (∀ (N : ℕ) (p : P),
      finite N p = ∑ n ∈ Finset.range N, coeff n p • atom n ∧ finite N p ∈ allowed) ∧
    (∀ N : ℕ, ‖extension - finite N‖ ≤ B * (∑' n, ‖coeff (N + n)‖)) ∧
    Tendsto finite atTop (𝓝 extension) ∧
    (∀ (k : ℕ) (detect : Y →L[ℝ] EuclideanSpace ℝ (Fin k)) (p : P),
      HasSum (fun n => coeff n p • detect (atom n)) (detect (extension p))) ∧
    (∀ (k : ℕ) (detect : Y →L[ℝ] EuclideanSpace ℝ (Fin k)) (N : ℕ) (R : ℝ),
      0 ≤ R → ∀ p : P, ‖p‖ ≤ R →
      ‖detect (extension p) - detect (finite N p)‖ ≤
        ‖detect‖ * R * (B * (∑' n, ‖coeff (N + n)‖))) := by
  intro P _ _ Y _ _ _ allowed atom coeff B hClosed hB hAtom hSumNorm
  let C : ℝ := ∑' n, ‖coeff n‖
  have hC : 0 ≤ C := tsum_nonneg fun n => norm_nonneg (coeff n)
  have hCoeffLe : ∀ (p : P) (n : ℕ), |coeff n p| ≤ ‖coeff n‖ * ‖p‖ := fun p n => by
    simpa [Real.norm_eq_abs] using (coeff n).le_opNorm p
  have hMulSum : ∀ p : P, Summable (fun n => ‖coeff n‖ * ‖p‖) := fun p =>
    hSumNorm.mul_right ‖p‖
  have hAbsSum : ∀ p : P, Summable (fun n => |coeff n p|) := fun p =>
    Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (hCoeffLe p) (hMulSum p)
  have hAbsTsum : ∀ p : P, (∑' n, |coeff n p|) ≤ C * ‖p‖ := by
    intro p
    calc
      ∑' n, |coeff n p|
          ≤ ∑' n, ‖coeff n‖ * ‖p‖ := (hAbsSum p).tsum_le_tsum (hCoeffLe p) (hMulSum p)
      _ = C * ‖p‖ := tsum_mul_right
  obtain ⟨extension, finite, hExtNorm, hHasSumAllowed, hFiniteProp, _hPtTendsto, hDetect⟩ :=
    KnotHolonomy.ProofExecution20261113.OriginalASDRelativeAbsoluteSummationPreservesItsAllowedSpace.absolute_relative_parameter_summation_has_its_finite_and_detected_values
      P Y allowed atom coeff B C hClosed hB hC hAtom (fun p => ⟨hAbsSum p, hAbsTsum p⟩)
  have hOpTail : ∀ N : ℕ, ‖extension - finite N‖ ≤ B * (∑' n, ‖coeff (N + n)‖) := by
    intro N
    have hTailNN : 0 ≤ B * (∑' n, ‖coeff (N + n)‖) :=
      mul_nonneg hB (tsum_nonneg fun n => norm_nonneg (coeff (N + n)))
    refine ContinuousLinearMap.opNorm_le_bound (extension - finite N) hTailNN fun p => ?_
    have hAbsTail : Summable (fun n => |coeff (N + n) p|) :=
      (hAbsSum p).comp_injective (add_right_injective N)
    have hNormTail : Summable (fun n => ‖coeff (N + n)‖ * ‖p‖) :=
      (hSumNorm.comp_injective (add_right_injective N)).mul_right ‖p‖
    calc
      ‖(extension - finite N) p‖
          = ‖extension p - finite N p‖ := by rw [sub_apply]
      _ ≤ B * (∑' n, |coeff (N + n) p|) := (hFiniteProp N p).2.2
      _ ≤ B * (∑' n, ‖coeff (N + n)‖ * ‖p‖) :=
          mul_le_mul_of_nonneg_left
            (hAbsTail.tsum_le_tsum (fun n => hCoeffLe p (N + n)) hNormTail) hB
      _ = B * ((∑' n, ‖coeff (N + n)‖) * ‖p‖) := by rw [tsum_mul_right]
      _ = (B * (∑' n, ‖coeff (N + n)‖)) * ‖p‖ := (mul_assoc _ _ _).symm
  have hTailRawZero : Tendsto (fun N : ℕ => ∑' n, ‖coeff (N + n)‖) atTop (𝓝 0) := by
    have hEq : (fun N : ℕ => ∑' n, ‖coeff (N + n)‖) =
        fun N : ℕ => C - ∑ n ∈ Finset.range N, ‖coeff n‖ := by
      funext N
      have hSplit : (∑ n ∈ Finset.range N, ‖coeff n‖) + (∑' n, ‖coeff (n + N)‖) = C :=
        hSumNorm.sum_add_tsum_nat_add N
      have hSub : (∑' n, ‖coeff (n + N)‖) = C - ∑ n ∈ Finset.range N, ‖coeff n‖ :=
        eq_sub_of_add_eq' hSplit
      rw [← hSub]
      exact tsum_congr fun n => by rw [Nat.add_comm]
    rw [hEq]
    simpa [C, sub_self] using (tendsto_const_nhds (x := C)).sub hSumNorm.hasSum.tendsto_sum_nat
  have hTailZero : Tendsto (fun N : ℕ => B * (∑' n, ‖coeff (N + n)‖)) atTop (𝓝 0) := by
    simpa [mul_zero] using hTailRawZero.const_mul B
  have hOpTendsto : Tendsto finite atTop (𝓝 extension) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero (fun _ => norm_nonneg _)
      (fun N => by rw [norm_sub_rev]; exact hOpTail N) hTailZero
  refine ⟨extension, finite, hExtNorm, hHasSumAllowed,
    fun N p => ⟨(hFiniteProp N p).1, (hFiniteProp N p).2.1⟩,
    hOpTail, hOpTendsto, fun k detect p => (hDetect k detect p).1, ?_⟩
  intro k detect N R _hR p hp
  have hTailNN : 0 ≤ B * (∑' n, ‖coeff (N + n)‖) :=
    mul_nonneg hB (tsum_nonneg fun n => norm_nonneg (coeff (N + n)))
  calc
    ‖detect (extension p) - detect (finite N p)‖
        = ‖detect ((extension - finite N) p)‖ := by
          rw [← map_sub, sub_apply]
    _ ≤ ‖detect‖ * ‖(extension - finite N) p‖ := detect.le_opNorm _
    _ ≤ ‖detect‖ * (‖extension - finite N‖ * ‖p‖) :=
        mul_le_mul_of_nonneg_left ((extension - finite N).le_opNorm p) (norm_nonneg detect)
    _ ≤ ‖detect‖ * ((B * (∑' n, ‖coeff (N + n)‖)) * R) :=
        mul_le_mul_of_nonneg_left (mul_le_mul (hOpTail N) hp (norm_nonneg p) hTailNN)
          (norm_nonneg detect)
    _ = ‖detect‖ * R * (B * (∑' n, ‖coeff (N + n)‖)) := by ring

end KnotHolonomy.ProofExecution20261113.OriginalASDRelativeAbsolutePerturbationsHaveUniformTails
