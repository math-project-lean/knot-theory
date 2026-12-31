import KnotHolonomy.ProofExecution20261113.TensorHSReadout

noncomputable section
open scoped BigOperators InnerProductSpace
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
run_cmd Lean.logInfo "TENSOR_BASIS_CHANGE:BEGIN_NOT_PASS"

namespace KnotHolonomy.ProofExecution20261113.TensorHSBasisChange
open TensorHSReadout
universe u v
variable {n r p : ℕ} {E : Type u} {F : Type v}
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [NormedAddCommGroup F] [InnerProductSpace ℝ F]

private theorem expansion (b b' : OrthonormalBasis (Fin n) ℝ E)
    (T : Tensor p E F) (β : Fin p → Fin n) :
    T (fun j => b' (β j)) = ∑ a : Fin p → Fin n,
      (∏ j, ⟪b (a j), b' (β j)⟫_ℝ) • T (fun j => b (a j)) := by
  classical
  have h : (fun j => b' (β j)) = (fun j => ∑ i : Fin n, ⟪b i, b' (β j)⟫_ℝ • b i) := by
    funext j
    exact (b.sum_repr' (b' (β j))).symm
  rw [h]
  change T.toMultilinearMap (fun j => ∑ i : Fin n, ⟪b i, b' (β j)⟫_ℝ • b i) = _
  rw [T.toMultilinearMap.map_sum]
  apply Finset.sum_congr rfl
  intro a _
  exact T.toMultilinearMap.map_smul_univ _ _

run_cmd Lean.logInfo "TENSOR_BASIS_CHANGE:EXPANSION_NOT_PASS"

private theorem gram (b b' : OrthonormalBasis (Fin n) ℝ E)
    (a c : Fin p → Fin n) :
    (∑ β : Fin p → Fin n,
       (∏ j, ⟪b (a j), b' (β j)⟫_ℝ) *
       (∏ j, ⟪b (c j), b' (β j)⟫_ℝ)) = if a = c then 1 else 0 := by
  classical
  simp_rw [← Finset.prod_mul_distrib]
  rw [← (Fintype.prod_sum (fun j (i : Fin n) =>
    ⟪b (a j), b' i⟫_ℝ * ⟪b (c j), b' i⟫_ℝ))]
  simp_rw [show ∀ j : Fin p, (∑ i : Fin n,
      ⟪b (a j), b' i⟫_ℝ * ⟪b (c j), b' i⟫_ℝ) =
      ⟪b (a j), b (c j)⟫_ℝ from fun j => by
        simpa only [real_inner_comm] using b'.sum_inner_mul_inner (b (a j)) (b (c j))]
  simp_rw [b.inner_eq_ite]
  by_cases h : a = c
  · subst c; simp
  · rw [if_neg h]
    have hj : ∃ j, a j ≠ c j := by
      by_contra hn
      apply h
      funext j
      by_contra hj
      exact hn ⟨j, hj⟩
    obtain ⟨j, hj⟩ := hj
    apply Finset.prod_eq_zero (Finset.mem_univ j)
    simp [hj]

run_cmd Lean.logInfo "TENSOR_BASIS_CHANGE:GRAM_NOT_PASS"

theorem coord_norm_basis_independent
    (bE bE' : OrthonormalBasis (Fin n) ℝ E)
    (bF bF' : OrthonormalBasis (Fin r) ℝ F) (T : Tensor p E F) :
    ‖coord bE bF T‖ = ‖coord bE' bF' T‖ := by
  classical
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [coord_norm_sq, coord_norm_sq]
  symm
  simp_rw [expansion bE bE' T]
  simp_rw [← real_inner_self_eq_norm_sq, inner_sum, sum_inner,
    real_inner_smul_left, real_inner_smul_right]
  calc
    _ = (∑ β : Fin p → Fin n, ∑ a : Fin p → Fin n, ∑ c : Fin p → Fin n,
      ((∏ j, ⟪bE (a j), bE' (β j)⟫_ℝ) *
       (∏ j, ⟪bE (c j), bE' (β j)⟫_ℝ)) *
        ⟪T (fun j => bE (a j)), T (fun j => bE (c j))⟫_ℝ) := by
          apply Finset.sum_congr rfl
          intro β _
          rw [Finset.sum_comm]
          simp only [mul_assoc]
    _ = ∑ a : Fin p → Fin n, ∑ c : Fin p → Fin n,
        (∑ β : Fin p → Fin n,
          (∏ j, ⟪bE (a j), bE' (β j)⟫_ℝ) *
          (∏ j, ⟪bE (c j), bE' (β j)⟫_ℝ)) *
        ⟪T (fun j => bE (a j)), T (fun j => bE (c j))⟫_ℝ := by
          simp_rw [Finset.sum_mul]
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro a _
          rw [Finset.sum_comm]
    _ = ∑ a : Fin p → Fin n, ⟪T (fun j => bE (a j)), T (fun j => bE (a j))⟫_ℝ := by
      simp [gram bE bE']

run_cmd Lean.logInfo "TENSOR_BASIS_CHANGE:SOURCE_EOF_NOT_PASS"
end KnotHolonomy.ProofExecution20261113.TensorHSBasisChange
