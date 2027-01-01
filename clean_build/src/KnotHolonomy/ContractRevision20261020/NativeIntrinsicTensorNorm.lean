import KnotHolonomy.ContractRevision20261020.NativeChartFrameBounds
import KnotHolonomy.ContractRevision20261020.NativeTwoSlotAlgebra
import KnotHolonomy.ContractRevision20261020.NativeAdjointChartIsometry

/-! The scalar norm of the ORIGINAL metric-weighted tensor is an intrinsic
finite expression in any fixed original chart. No measurability or continuity
of the point-dependent preferred frame is presupposed. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold BigOperators Matrix InnerProductSpace

namespace KnotHolonomy.ContractRevision20261020.NativeMetricCoordinates
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 CovariantSobolev
open NativeCovariantCalculus NativeTwoSlotAlgebra

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Model n) M]
  [IsManifold (𝓡 n) ∞ M] (g : SmoothMetric (n := n) M)

/-- The inverse metric Gram matrix in any actual tangent basis is the
contraction of the SAME original metric-frame change matrix with itself. -/
theorem actualMetricBasis_inverseGram (q : M)
    (b : Module.Basis (Fin n) ℝ (TangentSpace (𝓡 n) q)) :
    ((actualMetricBilinear g q).toMatrix b)⁻¹ =
      b.toMatrix (actualMetricBasis g q) * (b.toMatrix (actualMetricBasis g q))ᵀ := by
  let P := b.toMatrix (actualMetricBasis g q)
  let Q := (actualMetricBasis g q).toMatrix b
  have hPQ : P * Q = 1 := Module.Basis.toMatrix_mul_toMatrix_flip b (actualMetricBasis g q)
  have hQP : Q * P = 1 := Module.Basis.toMatrix_mul_toMatrix_flip (actualMetricBasis g q) b
  have hI : (actualMetricBilinear g q).toMatrix (actualMetricBasis g q) = 1 := by
    ext i j
    simp only [LinearMap.BilinForm.toMatrix_apply, actualMetricBasis_apply, Matrix.one_apply]
    exact actualMetricFrameIdentityGoal g q i j
  have hG : Qᵀ * Q = (actualMetricBilinear g q).toMatrix b := by
    have h := LinearMap.BilinForm.toMatrix_mul_basis_toMatrix
      (actualMetricBasis g q) b (actualMetricBilinear g q)
    simpa only [hI, Matrix.mul_one, Q] using h
  apply Matrix.inv_eq_right_inv
  rw [← hG]
  change (Qᵀ * Q) * (P * Pᵀ) = 1
  calc
    _ = Qᵀ * (Q * P) * Pᵀ := by simp only [Matrix.mul_assoc]
    _ = Qᵀ * Pᵀ := by rw [hQP, Matrix.mul_one]
    _ = (P * Q)ᵀ := (Matrix.transpose_mul P Q).symm
    _ = 1 := by rw [hPQ, Matrix.transpose_one]

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

/-- The scalar inner-product contraction of TWO maps over the SAME actual
metric frame. It is expressed by the genuine inverse metric in any basis. -/
theorem actualMetricFrame_inner_sum (q : M)
    (b : Module.Basis (Fin n) ℝ (TangentSpace (𝓡 n) q))
    (L R : TangentSpace (𝓡 n) q →ₗ[ℝ] W) :
    (∑ s : Fin n, ⟪L (metricFrame g q s), R (metricFrame g q s)⟫_ℝ) =
      ∑ i : Fin n, ∑ k : Fin n,
        ((actualMetricBilinear g q).toMatrix b)⁻¹ i k * ⟪L (b i), R (b k)⟫_ℝ := by
  let P := b.toMatrix (actualMetricBasis g q)
  have hv (s : Fin n) : metricFrame g q s = ∑ i : Fin n, P i s • b i := by
    simpa only [P, Module.Basis.toMatrix_apply, actualMetricBasis_apply] using
      (b.sum_repr (metricFrame g q s)).symm
  have hP (i k : Fin n) : (∑ s : Fin n, P i s * P k s) =
      ((actualMetricBilinear g q).toMatrix b)⁻¹ i k := by
    rw [actualMetricBasis_inverseGram]
    rfl
  calc
    _ = ∑ s : Fin n, ∑ i : Fin n, ∑ k : Fin n,
        (P i s * P k s) * ⟪L (b i), R (b k)⟫_ℝ := by
      apply Finset.sum_congr rfl
      intro s _
      rw [hv s]
      simp only [map_sum, map_smul, sum_inner, inner_sum, real_inner_smul_left,
        real_inner_smul_right]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro k _
      ring
    _ = ∑ i : Fin n, ∑ k : Fin n,
        (∑ s : Fin n, P i s * P k s) * ⟪L (b i), R (b k)⟫_ℝ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
      simp only [Finset.sum_mul]
    _ = _ := by simp only [hP]

variable (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V (𝓡 n)]
  {r : ℕ} (basis : Module.Basis (Fin r) ℝ F)

/-- Exact scalar norm square of the original rank-two coefficient array.
The formula has only fixed-basis tensor values and the inverse actual metric. -/
theorem actualWeightedTwoTensor_norm_sq_in_basis
    (a : Tensor (n := n) (V := V) 2) (q : M)
    (b : Module.Basis (Fin n) ℝ (TangentSpace (𝓡 n) q)) :
    ‖CovariantWeakSobolev.weightedTensor F g basis (fun _ => 1) a q‖ ^ 2 =
      ∑ j : Fin n, ∑ l : Fin n, ∑ i : Fin n, ∑ k : Fin n,
        ((actualMetricBilinear g q).toMatrix b)⁻¹ j l *
        (((actualMetricBilinear g q).toMatrix b)⁻¹ i k *
          ⟪a q ![b i, b j], a q ![b k, b l]⟫_ℝ) := by
  let T := twoSlotLinear (TangentSpace (𝓡 n) q) (V q) (a q).toMultilinearMap
  let H := ((actualMetricBilinear g q).toMatrix b)⁻¹
  have hT (v w : TangentSpace (𝓡 n) q) : T v w = a q ![v,w] :=
    twoSlotLinear_apply _ _ _ v w
  rw [actualWeightedTwoTensor_norm_sq]
  calc
    _ = ∑ s : Fin n, ∑ j : Fin n, ∑ l : Fin n,
        H j l * ⟪T (metricFrame g q s) (b j), T (metricFrame g q s) (b l)⟫_ℝ := by
      apply Finset.sum_congr rfl
      intro s _
      have h := actualMetricFrame_inner_sum g q b (T (metricFrame g q s))
        (T (metricFrame g q s))
      simpa only [hT, real_inner_self_eq_norm_sq, H] using h
    _ = ∑ j : Fin n, ∑ l : Fin n, H j l *
        (∑ s : Fin n, ⟪T (metricFrame g q s) (b j), T (metricFrame g q s) (b l)⟫_ℝ) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.sum_comm]
      simp only [Finset.mul_sum]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro l _
      have h := actualMetricFrame_inner_sum g q b (T.flip (b j)) (T.flip (b l))
      change (∑ s : Fin n, ⟪T (metricFrame g q s) (b j), T (metricFrame g q s) (b l)⟫_ℝ) =
        ∑ i : Fin n, ∑ k : Fin n, H i k * ⟪T (b i) (b j), T (b k) (b l)⟫_ℝ at h
      rw [h]
      simp only [Finset.mul_sum, hT, H]

end KnotHolonomy.ContractRevision20261020.NativeMetricCoordinates
