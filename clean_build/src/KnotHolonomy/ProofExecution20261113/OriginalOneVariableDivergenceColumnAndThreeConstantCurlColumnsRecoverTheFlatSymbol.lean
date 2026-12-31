import KnotHolonomy.ProofExecution20261113.OriginalReflectedCyclicPrincipalHasTheSameSignedFourRows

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

namespace KnotHolonomy.ProofExecution20261113.OriginalOneVariableDivergenceColumnAndThreeConstantCurlColumnsRecoverTheFlatSymbol

open private raw_trace raw_one raw_two raw_three delta determinant from
  KnotHolonomy.ProofExecution20261113.OriginalReflectedCyclicPrincipalHasTheSameSignedFourRows
open private matrixRead from
  KnotHolonomy.ProofExecution20261113.OriginalASDBodyChartParametrix
open private matrixReadRow from
  KnotHolonomy.ProofExecution20261113.OriginalASDActualBodySuppliesItsPeriodicMatrixCoefficients

private def reflection (i : Fin 4) : ℝ := if i = 0 then 1 else -1

private def reflected (i j k : Fin 4) : ℝ :=
  reflection i * signedRaw 1 (-(1 : ℝ)) i j k

private def wedge (i j a b : Fin 4) : ℝ :=
  determinant (delta i) (delta j) a b

private theorem wedge_swap (i j a b : Fin 4) :
    wedge j i a b = -wedge i j a b := by
  unfold wedge determinant
  ring

private theorem axes (i : Fin 4) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 :=
  (by decide : ∀ r : Fin 4, r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3) i

private theorem delta_split (j k : Fin 4) :
    delta j k =
      delta j 0 * delta k 0 + delta j 1 * delta k 1 +
      delta j 2 * delta k 2 + delta j 3 * delta k 3 := by
  rcases axes k with rfl | rfl | rfl | rfl <;> simp +decide [delta]

/-- The 31 minor has its cyclic orientation. The only symmetric term
is the coefficient of the zeroth test component. -/
private theorem column_expansion (i j k : Fin 4) :
    reflected i j k =
      delta j i * delta k 0 +
      (wedge i j 0 1 + wedge i j 2 3) * delta k 1 +
      (wedge i j 0 2 + wedge i j 3 1) * delta k 2 +
      (wedge i j 0 3 + wedge i j 1 2) * delta k 3 := by
  unfold reflected
  rcases axes i with rfl | rfl | rfl | rfl
  · rw [raw_trace, delta_split j k]
    simp +decide [reflection, wedge, determinant, delta]
  · rw [raw_one]
    rcases axes k with rfl | rfl | rfl | rfl <;>
      simp +decide [reflection, wedge, determinant, delta] <;> split_ifs <;> norm_num
  · rw [raw_two]
    rcases axes k with rfl | rfl | rfl | rfl <;>
      simp +decide [reflection, wedge, determinant, delta] <;> split_ifs <;> norm_num
  · rw [raw_three]
    rcases axes k with rfl | rfl | rfl | rfl <;>
      simp +decide [reflection, wedge, determinant, delta] <;> split_ifs <;> norm_num

private theorem first_column (i j : Fin 4) :
    reflected i j 0 = if i = j then 1 else 0 := by
  rw [column_expansion]
  simp +decide [delta, eq_comm]

private theorem curl_columns (k : Fin 4) (hk : k ≠ 0) (i j : Fin 4) :
    reflected i j k = -reflected j i k := by
  have hz : delta k 0 = 0 := ite_eq_right hk
  rw [column_expansion i j k, column_expansion j i k, hz]
  simp only [wedge_swap i j]
  ring

private theorem undo_reflection (i : Fin 4) (x : ℝ) :
    reflection i * (reflection i * x) = x := by
  by_cases hi : i = 0 <;> simp [reflection, hi]

private theorem flat_entry (A : G4) (hA : A = 1) (i j k : Fin 4) :
    reflection i * (if k = 0 then A j i else reflected i j k) =
      signedRaw 1 (-1) i j k := by
  have h : A j i = reflected i j 0 := by
    rw [hA, Matrix.one_apply, first_column]
    simp only [eq_comm]
  have he : (if k = 0 then A j i else reflected i j k) = reflected i j k := by
    split
    · subst k
      exact h
    · rfl
  rw [he]
  exact undo_reflection i _

private theorem smooth_entry {U : Set V} {A : V → G4}
    (hA : ContDiffOn ℝ ∞ A U) (i j k : Fin 4) :
    ContDiffOn ℝ ∞
      (fun z => reflection i * (if k = 0 then A z j i else reflected i j k)) U := by
  by_cases hk : k = 0
  · simp only [ite_eq_left hk]
    exact (contDiffOn_const (c := reflection i)).mul
      (contDiffOn_pi.mp (contDiffOn_pi.mp hA j) i)
  · simp only [ite_eq_right hk]
    exact contDiffOn_const

private theorem smooth_blocks {U : Set V} (D : V → Fin 4 → Fin 4 → ℝ)
    (hD : ∀ i k, ContDiffOn ℝ ∞ (fun z => D z i k) U) :
    ContDiffOn ℝ ∞ (fun z => Matrix.toEuclideanCLM (n := I) (𝕜 := ℝ)
      (fun u v => if u.1 = v.1 then D z u.2 v.2 else 0)) U := by
  apply matrixRead.contDiff.contDiffOn.comp _ (fun _ _ => Set.mem_univ _)
  apply contDiffOn_pi.mpr
  intro u
  apply contDiffOn_pi.mpr
  intro v
  by_cases h : u.1 = v.1
  · simp only [ite_eq_left h]
    exact hD u.2 v.2
  · simp only [ite_eq_right h]
    exact contDiffOn_const

private theorem evaluate_block (D : Fin 4 → Fin 4 → ℝ)
    (v : C) (h : Fin 3) (i : Fin 4) :
    (Matrix.toEuclideanCLM (n := I) (𝕜 := ℝ)
      (fun a b => if a.1 = b.1 then D a.2 b.2 else 0) v).ofLp (h,i) =
        ∑ k : Fin 4, D i k * v.ofLp (h,k) := by
  change (matrixRead _ v).ofLp (h,i) = _
  rw [matrixReadRow, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single h]
  · simp
  · intro c _ hc
    simp [Ne.symm hc]
  · simp

theorem one_variable_divergence_column_and_three_constant_curl_columns_recover_the_flat_symbol :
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
  ∀ z j (v : C) (h : Fin 3) (i : Fin 4),
    (P z j v).ofLp (h,i) = ∑ k : Fin 4, R i * T z i j k * v.ofLp (h,k) := by
  intro R Q
  refine ⟨first_column, curl_columns, ?_⟩
  intro U A hA T P
  refine ⟨?_, ?_, ?_⟩
  · intro j
    exact smooth_blocks (fun z i k => R i * T z i j k)
      (fun i k => smooth_entry hA i j k)
  · intro z hz j
    have h (i k : Fin 4) : R i * T z i j k = signedRaw 1 (-1) i j k :=
      flat_entry (A z) hz i j k
    unfold P signedPrincipal
    congr 1
    funext u v
    rw [h]
  · intro z j v h i
    exact evaluate_block (fun r k => R r * T z r j k) v h i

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
  ∀ z j (v : C) (h : Fin 3) (i : Fin 4),
    (P z j v).ofLp (h,i) = ∑ k : Fin 4, R i * T z i j k * v.ofLp (h,k) := one_variable_divergence_column_and_three_constant_curl_columns_recover_the_flat_symbol

end KnotHolonomy.ProofExecution20261113.OriginalOneVariableDivergenceColumnAndThreeConstantCurlColumnsRecoverTheFlatSymbol
