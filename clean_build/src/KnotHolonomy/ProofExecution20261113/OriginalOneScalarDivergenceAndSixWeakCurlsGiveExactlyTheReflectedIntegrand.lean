import KnotHolonomy.ProofExecution20261113.OriginalOneVariableDivergenceColumnAndThreeConstantCurlColumnsRecoverTheFlatSymbol

noncomputable section

open Set Function
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherFullAxisSignedPrincipal
open scoped Topology ContDiff BigOperators InnerProductSpace Matrix.Norms.Elementwise Matrix

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

namespace KnotHolonomy.ProofExecution20261113.OriginalOneScalarDivergenceAndSixWeakCurlsGiveExactlyTheReflectedIntegrand

open OriginalOneVariableDivergenceColumnAndThreeConstantCurlColumnsRecoverTheFlatSymbol

private theorem read_first_block (v : C) (y : Fin 4 → ℝ) :
    ⟪v, (WithLp.toLp 2 (fun h : I => if h.1 = 0 then y h.2 else 0) : C)⟫_ℝ =
      ∑ i : Fin 4, v.ofLp (0,i) * y i := by
  rw [PiLp.inner_apply]
  simp only [Real.inner_apply]
  change (∑ h : Fin 3 × Fin 4, v.ofLp h * (if h.1 = 0 then y h.2 else 0)) = _
  rw [Fintype.sum_prod_type, Finset.sum_eq_single (0 : Fin 3)]
  · simp
  · intro c _ hc
    simp [hc]
  · simp

private theorem cancel_sign (r a b x : ℝ) (hr : r = 1 ∨ r = -1) :
    r * a * b * (r * x) = a * x * b := by
  rcases hr with rfl | rfl <;> ring

theorem one_scalar_divergence_and_six_weak_curls_give_exactly_the_reflected_integrand :
    let R := fun i : Fin 4 => if i = 0 then (1 : ℝ) else -1;
  let Q := fun (i j k : Fin 4) => R i * signedRaw 1 (-(1 : ℝ)) i j k;
  (∀ i j, Q i j 0 = if i = j then 1 else 0) ∧
  (∀ k : Fin 4, k ≠ 0 → ∀ i j, Q i j k = -Q j i k) ∧
  ∀ (U : Set V) (A : V → G4), ContDiffOn ℝ ∞ A U →
  let T := fun (z : V) (i j k : Fin 4) => if k = 0 then A z j i else Q i j k;
  let P := fun (z : V) (j : Fin 4) => Matrix.toEuclideanCLM (n := I) (𝕜 := ℝ)
    (fun u v => if u.1 = v.1 then R u.2 * T z u.2 j v.2 else 0);
  (∀ j, ContDiffOn ℝ ∞ (fun z => P z j) U) ∧
  (∀ z, A z = 1 → ∀ j, P z j = signedPrincipal 1 (-1) j) ∧
  ∀ (z : V) (X : Fin 4 → ℝ) (D : Fin 4 → C),
    let Y : C := WithLp.toLp 2 (fun h : I => if h.1 = 0 then R h.2 * X h.2 else 0);
    ⟪∑ j, P z j (D j), Y⟫_ℝ =
      ∑ k : Fin 4, ∑ j : Fin 4, ∑ i : Fin 4, T z i j k * X i * (D j).ofLp (0,k) := by
  intro R Q
  have hM :=
    one_variable_divergence_column_and_three_constant_curl_columns_recover_the_flat_symbol
  refine ⟨hM.1, hM.2.1, ?_⟩
  intro U A hA T P
  obtain ⟨hsmooth, hflat, heval⟩ := hM.2.2 U A hA
  refine ⟨hsmooth, hflat, ?_⟩
  intro z X D Y
  have hr (i : Fin 4) : R i = 1 ∨ R i = -1 := by
    by_cases hi : i = 0 <;> simp [R, hi]
  have row (j : Fin 4) : ⟪P z j (D j), Y⟫_ℝ =
      ∑ k : Fin 4, ∑ i : Fin 4, T z i j k * X i * (D j).ofLp (0,k) := by
    unfold Y
    rw [read_first_block (P z j (D j)) (fun i => R i * X i)]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    have h : (P z j (D j)).ofLp (0,i) =
        ∑ k : Fin 4, R i * T z i j k * (D j).ofLp (0,k) :=
      heval z j (D j) 0 i
    rw [h, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro k _
    exact cancel_sign (R i) (T z i j k) ((D j).ofLp (0,k)) (X i) (hr i)
  rw [sum_inner]
  simp only [row]
  exact Finset.sum_comm

private theorem checkedExpected :
  let R := fun i : Fin 4 => if i = 0 then (1 : ℝ) else -1;
  let Q := fun (i j k : Fin 4) => R i * signedRaw 1 (-(1 : ℝ)) i j k;
  (∀ i j, Q i j 0 = if i = j then 1 else 0) ∧
  (∀ k : Fin 4, k ≠ 0 → ∀ i j, Q i j k = -Q j i k) ∧
  ∀ (U : Set V) (A : V → G4), ContDiffOn ℝ ∞ A U →
  let T := fun (z : V) (i j k : Fin 4) => if k = 0 then A z j i else Q i j k;
  let P := fun (z : V) (j : Fin 4) => Matrix.toEuclideanCLM (n := I) (𝕜 := ℝ)
    (fun u v => if u.1 = v.1 then R u.2 * T z u.2 j v.2 else 0);
  (∀ j, ContDiffOn ℝ ∞ (fun z => P z j) U) ∧
  (∀ z, A z = 1 → ∀ j, P z j = signedPrincipal 1 (-1) j) ∧
  ∀ (z : V) (X : Fin 4 → ℝ) (D : Fin 4 → C),
    let Y : C := WithLp.toLp 2 (fun h : I => if h.1 = 0 then R h.2 * X h.2 else 0);
    ⟪∑ j, P z j (D j), Y⟫_ℝ =
      ∑ k : Fin 4, ∑ j : Fin 4, ∑ i : Fin 4, T z i j k * X i * (D j).ofLp (0,k) := one_scalar_divergence_and_six_weak_curls_give_exactly_the_reflected_integrand

end KnotHolonomy.ProofExecution20261113.OriginalOneScalarDivergenceAndSixWeakCurlsGiveExactlyTheReflectedIntegrand
