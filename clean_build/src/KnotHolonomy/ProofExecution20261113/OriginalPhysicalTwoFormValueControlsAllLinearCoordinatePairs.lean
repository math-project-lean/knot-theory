import KnotHolonomy.ProofExecution20261113.OriginalOrientedMetricHasItsActualLinearOrthonormalCoordinates
import KnotHolonomy.ProofExecution20261113.OriginalSameRawAxisWindowOrderedCurvatureHasItsExactGramEnergy

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter MeasureTheory Matrix KnotHolonomy.FullContracts20261013
open scoped _root_.Topology ContDiff ENNReal NNReal BigOperators InnerProductSpace Matrix Matrix.Norms.Elementwise
open KnotHolonomy.ProofExecution20261113
open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4 V MetricField)
open OriginalAffineWeakConnectionEntersItsActualCoulombGraph (OriginalNativeAffineWeakRows)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (curvatureRow bracket)
open OriginalNativeCurvatureObservationsFeedTheirActualInnerPlateau (nativeObservedEnergyDensity)
open OriginalUnitBallDilationPreservesItsActualFormFiberNorms (metricTwoSquare)
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 600000
set_option maxHeartbeats 6000000
open KnotHolonomy.ProofExecution20261113.OriginalOrientedMetricHasItsActualLinearOrthonormalCoordinates
open KnotHolonomy.ProofExecution20261113.OriginalSameRawAxisWindowOrderedCurvatureHasItsExactGramEnergy (ordered_four_rows_eq_twice_metricTwoSquare)

namespace KnotHolonomy.ProofExecution20261113.OriginalPhysicalTwoFormValueControlsAllLinearCoordinatePairs

private abbrev Mat := Matrix (Fin 4) (Fin 4) ℝ
private abbrev Idx := Fin 4 × Fin 4

private def coeff (P : Mat) (a i : Idx) : ℝ := P a.1 i.1 * P a.2 i.2

private theorem coeff_mul (P Q : Mat) (a b : Idx) :
    (∑ i : Idx, coeff P a i * coeff Q i b) = coeff (P * Q) a b := by
  simp only [Fintype.sum_prod_type, coeff, Matrix.mul_apply]
  rw [Finset.sum_mul]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

private def pull {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : Mat) (f : Idx → E) (i : Idx) : E :=
  ∑ a : Idx, coeff P a i • f a

private theorem pull_twice {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Q T : Mat) (f : Idx → E) (i : Idx) :
    pull (Q * T) f i = pull T (pull Q f) i := by
  unfold pull
  simp only [← coeff_mul, Finset.sum_smul, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro a _
  rw [mul_comm]

private theorem entry_bound (T : Mat) (B : ℝ)
    (h : ∀ i : Fin 4, (Tᵀ * T) i i ≤ B) (a i : Fin 4) :
    (T a i) ^ 2 ≤ B := by
  have hs : (T a i) ^ 2 ≤ ∑ b : Fin 4, (T b i) ^ 2 :=
    Finset.single_le_sum (f := fun b => (T b i) ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ a)
  exact hs.trans (by simpa only [Matrix.mul_apply, Matrix.transpose_apply, sq] using h i)

private theorem pull_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : Mat) (f : Idx → E) (B D : ℝ) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hT : ∀ i : Fin 4, (Tᵀ * T) i i ≤ B)
    (hf : (∑ a : Idx, ‖f a‖ ^ 2) ≤ D ^ 2) (i : Idx) :
    ‖pull T f i‖ ≤ 16 * B * D := by
  have hc (a : Idx) : |coeff T a i| ≤ B := by
    apply (sq_le_sq₀ (abs_nonneg _) hB).mp
    rw [sq_abs, coeff, mul_pow, sq B]
    exact mul_le_mul (entry_bound T B hT a.1 i.1) (entry_bound T B hT a.2 i.2)
      (sq_nonneg _) hB
  have hd (a : Idx) : ‖f a‖ ≤ D := by
    apply (sq_le_sq₀ (norm_nonneg _) hD).mp
    exact (Finset.single_le_sum (f := fun b => ‖f b‖ ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ a)).trans hf
  unfold pull
  calc
    _ ≤ ∑ a : Idx, ‖coeff T a i • f a‖ := norm_sum_le _ _
    _ ≤ ∑ _a : Idx, B * D := by
      apply Finset.sum_le_sum
      intro a _
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul (hc a) (hd a) (norm_nonneg _) hB
    _ = 16 * B * D := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      norm_num [Idx, Fintype.card_prod, mul_assoc]

theorem the_actual_physical_half_square_bounds_every_linear_coordinate_pair :
  ∀ (G P : Matrix (Fin 4) (Fin 4) ℝ) (F : Fin 4 → Fin 4 → V) (B D : ℝ),
    G.PosDef → 0 ≤ B → 0 ≤ D →
    (∀ i : Fin 4, (Pᵀ * (G * P)) i i ≤ B) →
    2 * OriginalUnitBallDilationPreservesItsActualFormFiberNorms.metricTwoSquare G⁻¹ F ≤ D ^ 2 →
    ∀ i j : Fin 4, ‖∑ a : Fin 4, ∑ b : Fin 4, (P a i * P b j) • F a b‖ ≤ 16 * B * D := by
  intro G P F B D hG hB hD hP hF i j
  obtain ⟨L, hL⟩ :=
    the_original_metric_has_linear_orthonormal_coordinates_of_the_required_orientation
      G 1 hG (Or.inl rfl)
  let Q : Mat := fun a k => (L (S4StereographicMetric.basis k)).ofLp a
  have hQ : Qᵀ * (G * Q) = 1 := hL.1
  have hdet : 0 < (1 : ℝ) * Q.det := hL.2.1
  have hu : IsUnit Q.det := isUnit_iff_ne_zero.mpr (by simpa only [one_mul] using hdet.ne')
  let T := Q⁻¹ * P
  have hQT : Q * T = P := by
    unfold T
    rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hu, Matrix.one_mul]
  have hgram : Pᵀ * (G * P) = Tᵀ * T := by
    rw [← hQT, Matrix.transpose_mul, ← Matrix.mul_assoc G Q T, Matrix.mul_assoc Tᵀ Qᵀ,
      ← Matrix.mul_assoc Qᵀ (G * Q) T, hQ, Matrix.one_mul]
  have hT (k : Fin 4) : (Tᵀ * T) k k ≤ B := by
    rw [← hgram]
    exact hP k
  let f : Idx → V := fun a => F a.1 a.2
  have hsum : (∑ a : Idx, ‖pull Q f a‖ ^ 2) ≤ D ^ 2 := by
    simpa only [Fintype.sum_prod_type, pull, coeff, f] using
      (ordered_four_rows_eq_twice_metricTwoSquare G Q F hQ).trans_le hF
  have hb := pull_bound T (pull Q f) B D hB hD hT hsum (i,j)
  rw [← pull_twice, hQT] at hb
  simpa only [Fintype.sum_prod_type, pull, coeff, f] using hb

end KnotHolonomy.ProofExecution20261113.OriginalPhysicalTwoFormValueControlsAllLinearCoordinatePairs
