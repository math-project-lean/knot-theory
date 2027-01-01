import KnotHolonomy.ContractRevision20261020.PositiveWeightMetricIdentities

/-! Original inverse-Gram contraction equals contraction in its proved metric
frame. This file has no weight or differential-operator dependency. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold BigOperators Matrix MatrixOrder Matrix.Norms.L2Operator

namespace KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 CovariantSobolev
open KnotHolonomy.ContractRevision20261020.NativeMetricCoordinates

section MetricAlgebra
variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Model n) M]
  [IsManifold (𝓡 n) ∞ M]

theorem actualMetricGram_inv_inverseSqrt
    (g : SmoothMetric (n := n) M) (q : M) :
    (metricGram g q)⁻¹ = (CFC.sqrt (metricGram g q))⁻¹ *
      ((CFC.sqrt (metricGram g q))⁻¹)ᵀ := by
  let S := CFC.sqrt (metricGram g q)
  have hs : Sᵀ = S :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (metricGram g q))).isHermitian.isSymm
  have hu : IsUnit S.det :=
    (Matrix.isUnit_iff_isUnit_det S).mp (actualMetricGram_sqrt_isUnit g q)
  have hsq : S * S = metricGram g q :=
    CFC.sqrt_mul_sqrt_self _ (actualMetricGram_posDef g q).posSemidef.nonneg
  change (metricGram g q)⁻¹ = S⁻¹ * (S⁻¹)ᵀ
  rw [Matrix.transpose_nonsing_inv, hs]
  apply Matrix.inv_eq_left_inv
  calc
    (S⁻¹ * S⁻¹) * metricGram g q = (S⁻¹ * S⁻¹) * (S * S) := by rw [hsq]
    _ = S⁻¹ * ((S⁻¹ * S) * S) := by simp only [Matrix.mul_assoc]
    _ = 1 := by rw [Matrix.nonsing_inv_mul S hu, Matrix.one_mul, Matrix.nonsing_inv_mul S hu]

/-- Equality of the original inverse-Gram contraction and the contraction in
its proved metric frame, for the very same covector and vector-valued form. -/
theorem actualMetricContraction_eq_metricFrame
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (g : SmoothMetric (n := n) M) (q : M)
    (a : TangentSpace (𝓡 n) q →L[ℝ] ℝ) (b : TangentSpace (𝓡 n) q →L[ℝ] W) :
    (∑ i : Fin n, ∑ j : Fin n,
      (metricGram g q)⁻¹ i j • (a (tangentFrame q i) • b (tangentFrame q j))) =
      ∑ k : Fin n, a (metricFrame g q k) • b (metricFrame g q k) := by
  let R := (CFC.sqrt (metricGram g q))⁻¹
  calc
    (∑ i : Fin n, ∑ j : Fin n,
      (metricGram g q)⁻¹ i j • (a (tangentFrame q i) • b (tangentFrame q j))) =
        ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
          (R i k * R j k * a (tangentFrame q i)) • b (tangentFrame q j) := by
      rw [actualMetricGram_inv_inverseSqrt]
      simp only [R, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul,
        Finset.sum_smul, smul_smul]
    _ = ∑ i : Fin n, ∑ k : Fin n, ∑ j : Fin n,
          (R i k * R j k * a (tangentFrame q i)) • b (tangentFrame q j) := by
      apply Finset.sum_congr rfl
      intro i hi
      exact Finset.sum_comm
    _ = ∑ k : Fin n, ∑ i : Fin n, ∑ j : Fin n,
          (R i k * R j k * a (tangentFrame q i)) • b (tangentFrame q j) := Finset.sum_comm
    _ = ∑ k : Fin n, a (metricFrame g q k) • b (metricFrame g q k) := by
      apply Finset.sum_congr rfl
      intro k hk
      simp only [metricFrame, map_sum, map_smul, smul_eq_mul,
        Finset.sum_mul, Finset.sum_smul, Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j hj
      apply Finset.sum_congr rfl
      intro i hi
      change (R i k * R j k * a (tangentFrame q i)) • b (tangentFrame q j) =
        (R i k * a (tangentFrame q i) * R j k) • b (tangentFrame q j)
      congr 1
      ring

end MetricAlgebra

end KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
