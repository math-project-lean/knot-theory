import KnotHolonomy.ProofExecution20261113.OriginalTheLocalStrongMatrixAlgebraKeepsOneMoreDerivativeThroughPositiveNormalization
import KnotHolonomy.ProofExecution20261113.OriginalTheActualMatrixTransitionEquationGivesAllFourStrongOrdersWithoutAnyNewSubsequence
import KnotHolonomy.ProofExecution20261113.OriginalFiniteDimensionalGaugeReadingsKeepEveryStrongLocalWordUnderTheActualSmoothProducts
import KnotHolonomy.ProofExecution20261113.OriginalSmoothFourDimensionalOverlapTransfersAllActualCompactTests

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter MeasureTheory Function
open scoped _root_.Topology ContDiff ENNReal InnerProductSpace BigOperators Classical
open KnotHolonomy.ProofExecution20261113
open OriginalASDRegularSourcePRO002HigherFixedReadWeakJets (OrderedWeakJets)
open OriginalASDRegularSourcePRO002HigherOrdinaryWeakJetAlgebra
set_option maxHeartbeats 580000000
set_option maxRecDepth 134000
set_option synthInstance.maxHeartbeats 4700000
set_option synthInstance.maxSize 6000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open OriginalFiniteDimensionalGaugeReadingsKeepEveryStrongLocalWordUnderTheActualSmoothProducts OriginalTheActualMatrixTransitionEquationGivesAllFourStrongOrdersWithoutAnyNewSubsequence OriginalTheLocalStrongMatrixAlgebraKeepsOneMoreDerivativeThroughPositiveNormalization
open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2)
open scoped Matrix Matrix.Norms.Elementwise
set_option maxHeartbeats 950000000
set_option maxRecDepth 166000

namespace KnotHolonomy.ProofExecution20261113.OriginalTheFiniteGaugeAverageAndItsTrueDeterminantNormalizationKeepEveryActualConnectionRow

private def asContinuous {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : Matrix2 →ₗ[ℝ] Matrix2 →ₗ[ℝ] E) : Matrix2 →L[ℝ] Matrix2 →L[ℝ] E :=
  (LinearMap.toContinuousLinearMap.toLinearMap.comp T).toContinuousLinearMap

private def matrixProduct : Matrix2 →L[ℝ] Matrix2 →L[ℝ] Matrix2 :=
  asContinuous (LinearMap.mk₂ ℝ (fun A B : Matrix2 => A * B)
    (fun A B C => add_mul A B C) (fun r A B => smul_mul_assoc r A B)
    (fun A B C => mul_add A B C) (fun r A B => mul_smul_comm r A B))

private def matrixAdjProduct : Matrix2 →L[ℝ] Matrix2 →L[ℝ] Matrix2 :=
  asContinuous (LinearMap.mk₂ ℝ (fun A B : Matrix2 => A * star B)
    (fun A B C => add_mul A B (star C)) (fun r A B => smul_mul_assoc r A (star B))
    (fun A B C => by rw [star_add, mul_add])
    (fun r A B => by rw [star_smul, star_trivial, mul_smul_comm]))

private def determinantPair : Matrix2 →L[ℝ] Matrix2 →L[ℝ] ℝ :=
  asContinuous (LinearMap.mk₂ ℝ
    (fun A B : Matrix2 => Complex.reCLM (A 0 0 * B 1 1 - A 0 1 * B 1 0))
    (fun A B C => by
      rw [Matrix.add_apply, Matrix.add_apply, add_mul, add_mul, ← map_add]
      congr 1
      abel)
    (fun r A B => by
      rw [Matrix.smul_apply, Matrix.smul_apply, smul_mul_assoc, smul_mul_assoc, ← smul_sub,
        map_smul])
    (fun A B C => by
      rw [Matrix.add_apply, Matrix.add_apply, mul_add, mul_add, ← map_add]
      congr 1
      abel)
    (fun r A B => by
      rw [Matrix.smul_apply, Matrix.smul_apply, mul_smul_comm, mul_smul_comm, ← smul_sub,
        map_smul]))

private theorem determinantPair_self (A : Matrix2) : determinantPair A A = A.det.re := by
  rw [Matrix.det_fin_two]
  rfl

theorem the_same_local_weighted_unitary_comparisons_normalize_and_act_strongly_through_every_available_order :
  ∀ (k : ℕ) (x : V), x ∈ Metric.ball (0 : V) 1 →
    let N := fun M : Matrix2 => (Real.sqrt M.det.re)⁻¹ • M
    let D := fun (j : Fin 4) (f : ℕ → V → Matrix2) n z =>
      fderiv ℝ (f n) z (EuclideanSpace.single j (1 : ℝ))
    (∀ A B : ℕ → V → Matrix2, StrongWithRowsAt k x A → StrongWithRowsAt k x B →
      StrongWithRowsAt k x (fun n z => A n z * star (B n z))) ∧
    ∀ {ι : Type} [Fintype ι] (w : ι → V → ℝ) (H : ι → ℕ → V → Matrix2)
      (U : Set V), IsOpen U → x ∈ U → (∀ i, ContDiffOn ℝ ∞ (w i) U) →
      (∀ i, (∀ᶠ z in 𝓝 x, w i z = 0) ∨ StrongWithRowsAt k x (H i)) →
      let Q := fun n z => ∑ i, w i z • H i n z
      (∃ δ : ℝ, 0 < δ ∧ ∀ᶠ z in 𝓝 x, ∀ n, δ ≤ (Q n z).det.re) →
      let A := fun n z => N (Q n z)
      StrongWithRowsAt k x A ∧
      ∀ (b : Fin 4 → ℕ → V → Matrix2), (∀ j, StrongReadAt k x (b j)) →
        ∀ j, StrongReadAt k x (fun n z => (A n z * b j n z - D j A n z) * star (A n z)) := by
  intro k x hx N D
  obtain ⟨he, hfix, hsum, hprod, hroot⟩ :=
    the_actual_classical_rows_keep_their_strong_order_under_sums_products_and_inverse_square_root k x hx
  refine ⟨fun A B ha hb => hprod A B matrixAdjProduct ha hb, ?_⟩
  intro ι _ w H U ho hu hw hh Q hδ A
  let S : ℝ →L[ℝ] Matrix2 →L[ℝ] Matrix2 := ContinuousLinearMap.lsmul ℝ ℝ
  have hQ : StrongWithRowsAt k x Q := by
    refine hsum (fun i n z => w i z • H i n z) ?_
    intro i
    rcases hh i with hi | hi
    · refine he (fun _ _ => (0 : Matrix2)) _ (hfix (fun _ => (0 : Matrix2)) U ho hu
        contDiffOn_const) ?_
      filter_upwards [hi] with z hz
      intro n
      rw [hz, zero_smul]
    · exact hprod (fun _ => w i) (H i) S (hfix (w i) U ho hu (hw i)) hi
  have hdet : StrongWithRowsAt k x (fun n z => (Q n z).det.re) :=
    he _ _ (hprod Q Q determinantPair hQ hQ)
      (Eventually.of_forall fun z n => determinantPair_self (Q n z))
  have hA : StrongWithRowsAt k x A :=
    hprod _ Q S (hroot _ hdet hδ) hQ
  refine ⟨hA, ?_⟩
  intro b hb j
  have hAk := (local_matrix_readings_gain_every_order_from_the_actual_first_derivatives_and_the_same_coefficients
    (k+1) x hx).1 A hA.2.1 k (Nat.le_succ k)
  obtain ⟨_, hpair, _⟩ :=
    local_matrix_readings_gain_every_order_from_the_actual_first_derivatives_and_the_same_coefficients k x hx
  obtain ⟨_, _, hmap, _, hm⟩ :=
    local_strong_words_tested_by_linear_readings_allow_sums_and_every_smooth_bilinear_observation k x hx
  have hab : StrongReadAt k x (fun n z => A n z * b j n z) :=
    hm A (b j) U (fun _ => matrixProduct) hAk (hb j) ho hu contDiffOn_const
  have hp := hpair _ (D j A) hab (hA.2.2 j)
  have hd : StrongReadAt k x (fun n z => A n z * b j n z - D j A n z) :=
    hmap (ContinuousLinearMap.fst ℝ Matrix2 Matrix2 - ContinuousLinearMap.snd ℝ Matrix2 Matrix2) _ hp
  exact hm _ A U (fun _ => matrixAdjProduct) hd hAk ho hu contDiffOn_const

end KnotHolonomy.ProofExecution20261113.OriginalTheFiniteGaugeAverageAndItsTrueDeterminantNormalizationKeepEveryActualConnectionRow
