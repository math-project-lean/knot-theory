import KnotHolonomy.ContractRevision20261020.PositiveWeightMetricContraction
import KnotHolonomy.ContractRevision20261020.PositiveWeightTensorNorms

/-!
The actual inverse-metric trace of a rank-two tensor equals its trace in the
original metric frame. Its coefficient norm is bounded by the full original
rank-two coefficient norm; every ordered tensor entry is retained.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold BigOperators Matrix MatrixOrder Matrix.Norms.L2Operator

namespace KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 CovariantSobolev
open KnotHolonomy.ContractRevision20261020.NativeMetricCoordinates

section Algebra
variable {T W : Type*} [AddCommGroup T] [Module ℝ T] [TopologicalSpace T]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

private theorem twoTensor_linear_left_apply
    (B : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => T) W) (X Y : T) :
    B.toContinuousLinearMap ![0, Y] 0 X = B ![X, Y] := by
  change B (Function.update ![0, Y] 0 X) = B ![X, Y]
  congr 1
  funext i
  fin_cases i <;> simp

private theorem twoTensor_linear_right_apply
    (B : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => T) W) (X Y : T) :
    B.toContinuousLinearMap ![X, 0] 1 Y = B ![X, Y] := by
  change B (Function.update ![X, 0] 1 Y) = B ![X, Y]
  congr 1
  funext i
  fin_cases i <;> simp

theorem actualTwoTensor_sum_left {ι : Type*} [Fintype ι]
    (B : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => T) W) (X : ι → T) (Y : T) :
    B ![∑ i, X i, Y] = ∑ i, B ![X i, Y] := by
  rw [← twoTensor_linear_left_apply, map_sum]
  simp only [twoTensor_linear_left_apply]

theorem actualTwoTensor_sum_right {ι : Type*} [Fintype ι]
    (B : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => T) W) (X : T) (Y : ι → T) :
    B ![X, ∑ i, Y i] = ∑ i, B ![X, Y i] := by
  rw [← twoTensor_linear_right_apply, map_sum]
  simp only [twoTensor_linear_right_apply]

theorem actualTwoTensor_smul_left
    (B : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => T) W) (c : ℝ) (X Y : T) :
    B ![c • X, Y] = c • B ![X, Y] := by
  rw [← twoTensor_linear_left_apply, map_smul]
  simp only [twoTensor_linear_left_apply]

theorem actualTwoTensor_smul_right
    (B : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => T) W) (c : ℝ) (X Y : T) :
    B ![X, c • Y] = c • B ![X, Y] := by
  rw [← twoTensor_linear_right_apply, map_smul]
  simp only [twoTensor_linear_right_apply]

/-- A finite diagonal trace uses its actual number of summands. -/
theorem actualFiniteTrace_norm_sq_le {ι : Type*} [Fintype ι] (B : ι → ι → W) :
    ‖∑ i, B i i‖^2 ≤ (Fintype.card ι : ℝ) * ∑ i, ∑ j, ‖B i j‖^2 := by
  classical
  have hn := norm_sum_le (s := Finset.univ) (fun i => B i i)
  have hs := (sq_le_sq₀ (norm_nonneg _) (Finset.sum_nonneg
    (fun i hi => norm_nonneg (B i i)))).mpr hn
  have hc := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun _ : ι => (1 : ℝ)) (fun i => ‖B i i‖)
  have hd : (∑ i, ‖B i i‖^2) ≤ ∑ i, ∑ j, ‖B i j‖^2 := by
    apply Finset.sum_le_sum
    intro i hi
    exact Finset.single_le_sum (fun j hj => sq_nonneg ‖B i j‖) (Finset.mem_univ i)
  apply hs.trans
  apply le_trans (by simpa only [one_mul, one_pow, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, mul_one] using hc)
  exact mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg _)

end Algebra

section Metric
variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Model n) M]
  [IsManifold (𝓡 n) ∞ M]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  (g : SmoothMetric (n := n) M) (q : M)

/-- This is the same inverse-Gram contraction used by the original
negativeCodifferentialAction, applied to an actual continuous bilinear tensor. -/
theorem actualTwoTensor_trace_eq_metricFrame
    (B : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => TangentSpace (𝓡 n) q) W) :
    (∑ i : Fin n, ∑ j : Fin n,
      (metricGram g q)⁻¹ i j • B ![tangentFrame q i, tangentFrame q j]) =
      ∑ k : Fin n, B ![metricFrame g q k, metricFrame g q k] := by
  let R := (CFC.sqrt (metricGram g q))⁻¹
  calc
    (∑ i : Fin n, ∑ j : Fin n,
      (metricGram g q)⁻¹ i j • B ![tangentFrame q i, tangentFrame q j]) =
        ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
          (R i k * R j k) • B ![tangentFrame q i, tangentFrame q j] := by
      rw [actualMetricGram_inv_inverseSqrt]
      simp only [R, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_smul]
    _ = ∑ i : Fin n, ∑ k : Fin n, ∑ j : Fin n,
          (R i k * R j k) • B ![tangentFrame q i, tangentFrame q j] := by
      apply Finset.sum_congr rfl
      intro i hi
      exact Finset.sum_comm
    _ = ∑ k : Fin n, ∑ i : Fin n, ∑ j : Fin n,
          (R i k * R j k) • B ![tangentFrame q i, tangentFrame q j] := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro k hk
      simp only [metricFrame, actualTwoTensor_sum_left, actualTwoTensor_sum_right,
        actualTwoTensor_smul_left, actualTwoTensor_smul_right, Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j hj
      apply Finset.sum_congr rfl
      intro i hi
      change (R i k * R j k) • B ![tangentFrame q i, tangentFrame q j] =
        (R j k * R i k) • B ![tangentFrame q i, tangentFrame q j]
      rw [mul_comm]

end Metric

section Tensor
variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Model n) M]
  [IsManifold (𝓡 n) ∞ M]
  (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V (𝓡 n)]
  (g : SmoothMetric (n := n) M) {r : ℕ} (basis : Module.Basis (Fin r) ℝ F)

def actualMetricTraceTensor (B : Tensor (n := n) (V := V) 2) :
    Tensor (n := n) (V := V) 0 := fun q =>
  ContinuousMultilinearMap.constOfIsEmpty ℝ
    (fun _ : Fin 0 => TangentSpace (𝓡 n) q)
    (∑ i : Fin n, ∑ j : Fin n,
      (metricGram g q)⁻¹ i j • B q ![tangentFrame q i, tangentFrame q j])

theorem actualMetricTraceTensor_nativeCoefficient_sq_bound
    (B : Tensor (n := n) (V := V) 2) (q : M) :
    ‖CovariantWeakSobolev.weightedTensor F g basis (fun _ => 1)
      (actualMetricTraceTensor g B) q‖^2 ≤
      (n : ℝ) * ‖CovariantWeakSobolev.weightedTensor F g basis (fun _ => 1) B q‖^2 := by
  rw [actualWeightedTensor_norm_sq, actualWeightedTwoTensor_norm_sq]
  simp only [actualMetricTraceTensor, ContinuousMultilinearMap.constOfIsEmpty_apply,
    Fintype.sum_unique, actualTwoTensor_trace_eq_metricFrame]
  simpa only [Fintype.card_fin] using actualFiniteTrace_norm_sq_le
    (fun i j : Fin n => B q ![metricFrame g q i, metricFrame g q j])

end Tensor

end KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
