import KnotHolonomy.ProofExecution20261113.OriginalBallCapHasItsActualNormalizedMetricAtTheBoundary

noncomputable section

open Set Filter Function Matrix
open scoped _root_.Topology ContDiff BigOperators Matrix

set_option autoImplicit false
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.OriginalBallCoordinatesHaveTheirActualPiolaCancellation

open OriginalNormalZeroHalfSpaceJetsHaveTheirActualReflection (E flatBasis)

abbrev Coefficients := Matrix (Fin 4) (Fin 4) ℝ

def rowDerivative (D : E → Coefficients) (q : E) (i j : Fin 4) (l : Fin 4) : ℝ :=
  fderiv ℝ (fun x => D x j l) q (flatBasis i)

def closedRowsAt (D : E → Coefficients) (q : E) : Prop :=
  ∀ i j l : Fin 4, rowDerivative D q i j l = rowDerivative D q l j i

def densityInverseEntry (D : E → Coefficients) (i k : Fin 4) (q : E) : ℝ :=
  |(D q).det| * ((D q)⁻¹) i k

def ExpectedActualAdjugateEntryDerivative : Prop :=
  ∀ (D : E → Coefficients) (q : E) (i k : Fin 4),
    (∀ j l, DifferentiableAt ℝ (fun x => D x j l) q) →
    let B := (D q).updateRow k (Pi.single i 1)
    fderiv ℝ (fun x => (D x).adjugate i k) q (flatBasis i) =
      ∑ j ∈ (Finset.univ.erase k), (B.updateRow j (rowDerivative D q i j)).det

def ExpectedActualSymmetricPairCancelsItsRow : Prop :=
  ∀ (D : E → Coefficients) (q : E) (k j : Fin 4), j ≠ k →
    closedRowsAt D q →
    (∑ i : Fin 4,
      (((D q).updateRow k (Pi.single i 1)).updateRow j (rowDerivative D q i j)).det) = 0

def ExpectedActualAdjugateColumnIsDivergenceFree : Prop :=
  ∀ (D : E → Coefficients) (q : E),
    (∀ j l, DifferentiableAt ℝ (fun x => D x j l) q) → closedRowsAt D q →
    ∀ k : Fin 4, (∑ i : Fin 4, fderiv ℝ (fun x => (D x).adjugate i k) q (flatBasis i)) = 0

def ExpectedActualDensityInverseColumnIsDivergenceFree : Prop :=
  ∀ (D : E → Coefficients) (q : E),
    (∀ j l, DifferentiableAt ℝ (fun x => D x j l) q) → closedRowsAt D q →
    (D q).det ≠ 0 →
    let sign : ℝ := if 0 < (D q).det then 1 else -1
    (∀ᶠ x in nhds q, ∀ i k : Fin 4, densityInverseEntry D i k x = sign * (D x).adjugate i k) ∧
    ∀ k : Fin 4,
      (∀ i : Fin 4, DifferentiableAt ℝ (densityInverseEntry D i k) q) ∧
      (∑ i : Fin 4, fderiv ℝ (densityInverseEntry D i k) q (flatBasis i)) = 0

set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

private def determinantMap :
    ContinuousMultilinearMap ℝ (fun _ : Fin 4 => Fin 4 → ℝ) ℝ where
  toMultilinearMap := (Matrix.detRowAlternating (n := Fin 4) (R := ℝ)).toMultilinearMap
  cont := (continuous_id.matrix_det : Continuous (fun M : Coefficients => M.det))

private def matrixEntryDerivative (D : E → Coefficients) (q : E) : E →L[ℝ] (Fin 4 → Fin 4 → ℝ) :=
  ContinuousLinearMap.pi fun j : Fin 4 =>
    ContinuousLinearMap.pi fun l : Fin 4 => fderiv ℝ (fun x => D x j l) q

private theorem hasFDerivAt_determinant {D : E → Coefficients} {q : E}
    (hD : ∀ j l, DifferentiableAt ℝ (fun x => D x j l) q) :
    HasFDerivAt (fun x => (D x).det) ((determinantMap.linearDeriv (fun j l => D q j l)).comp (matrixEntryDerivative D q)) q := by
  have hMatrix : HasFDerivAt (fun x j l => D x j l) (matrixEntryDerivative D q) q := by
    exact hasFDerivAt_pi.mpr fun j => hasFDerivAt_pi.mpr fun l => (hD j l).hasFDerivAt
  exact (determinantMap.hasFDerivAt (fun j l => D q j l)).comp q hMatrix

private theorem determinant_derivative_by_rows {D : E → Coefficients} {q v : E}
    (hD : ∀ j l, DifferentiableAt ℝ (fun x => D x j l) q) :
    fderiv ℝ (fun x => (D x).det) q v =
      ∑ j : Fin 4, ((D q).updateRow j (fun l => fderiv ℝ (fun x => D x j l) q v)).det := by
  rw [(hasFDerivAt_determinant hD).fderiv, ContinuousLinearMap.comp_apply,
    ContinuousMultilinearMap.linearDeriv_apply]
  rfl

private theorem differentiable_updated_entries {D : E → Coefficients} {q : E}
    (hD : ∀ j l, DifferentiableAt ℝ (fun x => D x j l) q) (k : Fin 4) (b : Fin 4 → ℝ) :
    ∀ j l, DifferentiableAt ℝ (fun x => ((D x).updateRow k b) j l) q := by
  intro j l
  by_cases hj : j = k
  · subst j
    simpa only [Matrix.updateRow_self] using
      (differentiableAt_const (b l) : DifferentiableAt ℝ (fun _ : E => b l) q)
  · simpa only [Matrix.updateRow_ne hj] using hD j l

private theorem differentiable_adjugate_entry {D : E → Coefficients} {q : E}
    (hD : ∀ j l, DifferentiableAt ℝ (fun x => D x j l) q) (i k : Fin 4) :
    DifferentiableAt ℝ (fun x => (D x).adjugate i k) q := by
  simp_rw [Matrix.adjugate_apply]
  exact (hasFDerivAt_determinant (differentiable_updated_entries hD k (Pi.single i 1))).differentiableAt

theorem the_actual_adjugate_entry_has_its_ordered_derivative :
    ExpectedActualAdjugateEntryDerivative := by
  intro D q i k hD
  dsimp only
  let B (x : E) : Coefficients := (D x).updateRow k (Pi.single i 1)
  let h (j : Fin 4) : ℝ :=
    ((B q).updateRow j (fun l => fderiv ℝ (fun x => B x j l) q (flatBasis i))).det
  have he : fderiv ℝ (fun x => (D x).adjugate i k) q (flatBasis i) = ∑ j : Fin 4, h j := by
    simp_rw [Matrix.adjugate_apply]
    exact determinant_derivative_by_rows (differentiable_updated_entries hD k (Pi.single i 1))
  have hk : h k = 0 := by
    unfold h
    apply Matrix.det_eq_zero_of_row_eq_zero k
    intro l
    simp [B]
  have hErase : (∑ j ∈ Finset.univ.erase k, h j) + h k = ∑ j : Fin 4, h j :=
    Finset.sum_erase_add Finset.univ h (Finset.mem_univ k)
  rw [hk, add_zero] at hErase
  rw [he, ← hErase]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjk := (Finset.mem_erase.mp hj).1
  simp [h, B, Matrix.updateRow_ne hjk]
  rfl

private theorem det_updated_row_basis_sum (M : Coefficients) (j : Fin 4) (b : Fin 4 → ℝ) :
    (M.updateRow j b).det =
      ∑ l : Fin 4, b l * (M.updateRow j (Pi.single l 1)).det := by
  have hBasis : b = ∑ l : Fin 4, b l • Pi.single l (1 : ℝ) := by
    funext l
    simp [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite]
  have hSum (S : Finset (Fin 4)) :
      (M.updateRow j (∑ l ∈ S, b l • Pi.single l (1 : ℝ))).det =
        ∑ l ∈ S, b l * (M.updateRow j (Pi.single l 1)).det := by
    induction S using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact Matrix.det_eq_zero_of_row_eq_zero j (fun l => by simp)
    | insert l S hl ih =>
      simp only [Finset.sum_insert hl, Matrix.det_updateRow_add, Matrix.det_updateRow_smul, ih]
  exact (congrArg (fun b' => (M.updateRow j b').det) hBasis).trans (hSum Finset.univ)

private theorem det_basis_rows_swap (M : Coefficients) {j k : Fin 4} (hjk : j ≠ k)
    (i l : Fin 4) :
    ((M.updateRow k (Pi.single l 1)).updateRow j (Pi.single i 1)).det =
      -((M.updateRow k (Pi.single i 1)).updateRow j (Pi.single l 1)).det := by
  let A := (M.updateRow k (Pi.single i 1)).updateRow j (Pi.single l 1)
  have hSwap : (M.updateRow k (Pi.single l 1)).updateRow j (Pi.single i 1) =
      A.submatrix (Equiv.swap j k) id := by
    ext r s
    by_cases hj : r = j
    · subst r
      simp [A, Matrix.submatrix_apply, hjk.symm]
    · by_cases hk : r = k
      · subst r
        simp [A, Matrix.submatrix_apply, hjk.symm]
      · simp [A, Matrix.submatrix_apply, Equiv.swap_apply_of_ne_of_ne hj hk, hj, hk]
  rw [hSwap, Matrix.det_permute, Equiv.Perm.sign_swap hjk]
  simp [A]

theorem the_same_symmetric_partial_pair_cancels_its_determinant_row :
    ExpectedActualSymmetricPairCancelsItsRow := by
  intro D q k j hjk hClosed
  let entry (i l : Fin 4) := rowDerivative D q i j l *
    (((D q).updateRow k (Pi.single i 1)).updateRow j (Pi.single l 1)).det
  have hExpand :
      (∑ i : Fin 4, (((D q).updateRow k (Pi.single i 1)).updateRow j
        (rowDerivative D q i j)).det) = ∑ i : Fin 4, ∑ l : Fin 4, entry i l :=
    Finset.sum_congr rfl fun i _ =>
      det_updated_row_basis_sum ((D q).updateRow k (Pi.single i 1)) j (rowDerivative D q i j)
  have hAnt (i l : Fin 4) : entry l i = -entry i l := by
    unfold entry
    rw [hClosed l j i, det_basis_rows_swap (D q) hjk i l, mul_neg]
  have hSum : (∑ i : Fin 4, ∑ l : Fin 4, entry i l) = -(∑ i : Fin 4, ∑ l : Fin 4, entry i l) := by
    calc
      _ = ∑ i : Fin 4, ∑ l : Fin 4, entry l i := Finset.sum_comm
      _ = ∑ i : Fin 4, ∑ l : Fin 4, -entry i l :=
        Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => hAnt i l
      _ = _ := by simp only [Finset.sum_neg_distrib]
  rw [hExpand]
  linarith only [hSum]

theorem the_actual_adjugate_column_has_zero_divergence :
    ExpectedActualAdjugateColumnIsDivergenceFree := by
  intro D q hD hClosed k
  simp_rw [the_actual_adjugate_entry_has_its_ordered_derivative D q _ k hD]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro j hj
  exact the_same_symmetric_partial_pair_cancels_its_determinant_row D q k j
    (Finset.mem_erase.mp hj).1 hClosed

private theorem densityInverseEntry_eq_signed_adjugate (M : Coefficients) {s : ℝ}
    (hM : M.det ≠ 0) (hAbs : |M.det| = s * M.det) (i k : Fin 4) :
    |M.det| * M⁻¹ i k = s * M.adjugate i k := by
  rw [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul, hAbs]
  calc
    _ = s * ((M.det * (M.det)⁻¹) * M.adjugate i k) := by ring
    _ = _ := by rw [mul_inv_cancel₀ hM, one_mul]

theorem the_actual_density_inverse_column_has_zero_divergence :
    ExpectedActualDensityInverseColumnIsDivergenceFree := by
  intro D q hD hClosed hNZ
  dsimp only
  let sign : ℝ := if 0 < (D q).det then 1 else -1
  have hDet : ContinuousAt (fun x => (D x).det) q :=
    (hasFDerivAt_determinant hD).differentiableAt.continuousAt
  have hGerm : ∀ᶠ x in nhds q, ∀ i k : Fin 4,
      densityInverseEntry D i k x = sign * (D x).adjugate i k := by
    by_cases hPos : 0 < (D q).det
    · filter_upwards [continuousAt_const.eventually_lt hDet hPos] with x hx
      intro i k
      exact densityInverseEntry_eq_signed_adjugate (D x) hx.ne' (by
        rw [show sign = 1 from ite_eq_left hPos, one_mul, abs_of_pos hx]) i k
    · have hNeg : (D q).det < 0 := lt_of_le_of_ne (le_of_not_gt hPos) hNZ
      filter_upwards [hDet.eventually_lt continuousAt_const hNeg] with x hx
      intro i k
      exact densityInverseEntry_eq_signed_adjugate (D x) hx.ne (by
        rw [show sign = -1 from ite_eq_right hPos, neg_one_mul, abs_of_neg hx]) i k
  refine ⟨hGerm, fun k => ?_⟩
  have hDerivative (i : Fin 4) :
      HasFDerivAt (densityInverseEntry D i k)
        (sign • fderiv ℝ (fun x => (D x).adjugate i k) q) q := by
    apply ((differentiable_adjugate_entry hD i k).hasFDerivAt.const_smul sign).congr_of_eventuallyEq
    exact hGerm.mono fun x h => h i k
  refine ⟨fun i => (hDerivative i).differentiableAt, ?_⟩
  have hValue (i : Fin 4) :
      fderiv ℝ (densityInverseEntry D i k) q (flatBasis i) =
        sign * fderiv ℝ (fun x => (D x).adjugate i k) q (flatBasis i) := by
    rw [(hDerivative i).fderiv]
    rfl
  simp only [hValue, ← Finset.mul_sum,
    the_actual_adjugate_column_has_zero_divergence D q hD hClosed k, mul_zero]

#print axioms the_actual_adjugate_entry_has_its_ordered_derivative
#print axioms the_same_symmetric_partial_pair_cancels_its_determinant_row
#print axioms the_actual_adjugate_column_has_zero_divergence
#print axioms the_actual_density_inverse_column_has_zero_divergence


end KnotHolonomy.ProofExecution20261113.OriginalBallCoordinatesHaveTheirActualPiolaCancellation
