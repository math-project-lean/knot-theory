import KnotHolonomy.ContractRevision20261020.NativeFixedChartTensorNorm

/-!
The original metric tensor norm in every rank, expressed in one genuine
fixed basis. This extends the accepted rank-two scalar formula by exact
finite multilinearity. No regularity of the preferred frame selector is
used. The two contracted tensors share the same original tangent basis.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold BigOperators Matrix InnerProductSpace

namespace KnotHolonomy.ContractRevision20261020.NativeMetricCoordinates
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 CovariantSobolev

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Model n) M]
  [IsManifold (𝓡 n) ∞ M]
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

theorem nativeTensor_arbitraryBasis_expansion (q : M) {p : ℕ}
    (b : Module.Basis (Fin n) ℝ (TangentSpace (𝓡 n) q))
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin p => TangentSpace (𝓡 n) q) W)
    (v : Fin p → TangentSpace (𝓡 n) q) :
    T v = ∑ index : Fin p → Fin n,
      (∏ j : Fin p, b.repr (v j) (index j)) • T (fun j => b (index j)) := by
  calc
    T v = T (fun j => ∑ i : Fin n, b.repr (v j) i • b i) := by
      congr 1
      funext j
      exact (b.sum_repr (v j)).symm
    _ = _ := by
      change T.toMultilinearMap (fun j => ∑ i : Fin n, b.repr (v j) i • b i) = _
      rw [MultilinearMap.map_sum]
      simp only [MultilinearMap.map_smul_univ,ContinuousMultilinearMap.coe_coe]

/-- The actual Hilbert-Schmidt pairing of two original tensors, in any
fixed tangent basis, with the genuine inverse metric in every slot. -/
theorem actualMetricFrame_tensor_pairing_in_basis
    (g : SmoothMetric (n := n) M) (q : M) {p : ℕ}
    (b : Module.Basis (Fin n) ℝ (TangentSpace (𝓡 n) q))
    (T S : ContinuousMultilinearMap ℝ (fun _ : Fin p => TangentSpace (𝓡 n) q) W) :
    (∑ index : Fin p → Fin n,
      ⟪T (fun j => metricFrame g q (index j)),S (fun j => metricFrame g q (index j))⟫_ℝ) =
      ∑ i : Fin p → Fin n, ∑ k : Fin p → Fin n,
        (∏ j : Fin p, ((actualMetricBilinear g q).toMatrix b)⁻¹ (i j) (k j)) *
          ⟪T (fun j => b (i j)),S (fun j => b (k j))⟫_ℝ := by
  let P := b.toMatrix (actualMetricBasis g q)
  let H := ((actualMetricBilinear g q).toMatrix b)⁻¹
  have hP (i k : Fin n) : (∑ s : Fin n, P i s * P k s) = H i k := by
    dsimp [H]
    rw [actualMetricBasis_inverseGram]
    rfl
  have hcoef (i k : Fin p → Fin n) :
      (∑ s : Fin p → Fin n, (∏ j : Fin p, P (i j) (s j)) *
        (∏ j : Fin p, P (k j) (s j))) = ∏ j : Fin p, H (i j) (k j) := by
    simp only [← Finset.prod_mul_distrib]
    calc
      _ = ∏ j : Fin p, ∑ s : Fin n, P (i j) s * P (k j) s :=
        (Fintype.prod_sum (fun (j : Fin p) (s : Fin n) => P (i j) s * P (k j) s)).symm
      _ = _ := by simp only [hP]
  have hexp (R : ContinuousMultilinearMap ℝ (fun _ : Fin p => TangentSpace (𝓡 n) q) W)
      (s : Fin p → Fin n) :
      R (fun j => metricFrame g q (s j)) = ∑ i : Fin p → Fin n,
        (∏ j : Fin p, P (i j) (s j)) • R (fun j => b (i j)) := by
    simpa only [P,Module.Basis.toMatrix_apply,actualMetricBasis_apply] using
      nativeTensor_arbitraryBasis_expansion q b R (fun j => metricFrame g q (s j))
  calc
    _ = ∑ s : Fin p → Fin n, ∑ i : Fin p → Fin n, ∑ k : Fin p → Fin n,
        ((∏ j : Fin p, P (i j) (s j)) * (∏ j : Fin p, P (k j) (s j))) *
          ⟪T (fun j => b (i j)),S (fun j => b (k j))⟫_ℝ := by
      apply Finset.sum_congr rfl
      intro s _
      rw [hexp T s,hexp S s]
      simp only [sum_inner,inner_sum,real_inner_smul_left,real_inner_smul_right]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro k _
      ring
    _ = ∑ i : Fin p → Fin n, ∑ k : Fin p → Fin n,
        (∑ s : Fin p → Fin n, (∏ j : Fin p, P (i j) (s j)) *
          (∏ j : Fin p, P (k j) (s j))) *
            ⟪T (fun j => b (i j)),S (fun j => b (k j))⟫_ℝ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
      simp only [Finset.sum_mul]
    _ = _ := by simp only [hcoef,H]

variable (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V (𝓡 n)]
  (g : SmoothMetric (n := n) M) {r : ℕ} (basis : Module.Basis (Fin r) ℝ F)

theorem actualWeightedTensor_norm_sq_in_basis {p : ℕ}
    (T : Tensor (n := n) (V := V) p) (q : M)
    (b : Module.Basis (Fin n) ℝ (TangentSpace (𝓡 n) q)) :
    ‖CovariantWeakSobolev.weightedTensor F g basis (fun _ => 1) T q‖^2 =
      ∑ i : Fin p → Fin n, ∑ k : Fin p → Fin n,
        (∏ j : Fin p, ((actualMetricBilinear g q).toMatrix b)⁻¹ (i j) (k j)) *
          ⟪T q (fun j => b (i j)),T q (fun j => b (k j))⟫_ℝ := by
  rw [actualWeightedTensor_norm_sq]
  simpa only [real_inner_self_eq_norm_sq] using
    actualMetricFrame_tensor_pairing_in_basis g q b (T q) (T q)

/-- Exact scalar identity in every original fixed chart, in every rank. -/
theorem actualWeightedTensor_norm_sq_fixedChart {p : ℕ}
    (T : Tensor (n := n) (V := V) p) (a : M) (z : Model n)
    (hz : z ∈ (extChartAt (𝓡 n) a).target) :
    ‖CovariantWeakSobolev.weightedTensor F g basis (fun _ => 1) T
      ((extChartAt (𝓡 n) a).symm z)‖^2 =
      ∑ i : Fin p → Fin n, ∑ k : Fin p → Fin n,
        (∏ j : Fin p, (chartMetric g a z)⁻¹ (i j) (k j)) *
          ⟪T ((extChartAt (𝓡 n) a).symm z) (fun j => chartFrame a z (i j)),
            T ((extChartAt (𝓡 n) a).symm z) (fun j => chartFrame a z (k j))⟫_ℝ := by
  simpa only [actualFixedChartTangentBasis_gram,actualFixedChartTangentBasis_apply] using
    actualWeightedTensor_norm_sq_in_basis F g basis T ((extChartAt (𝓡 n) a).symm z)
      (actualFixedChartTangentBasis a z hz)

end KnotHolonomy.ContractRevision20261020.NativeMetricCoordinates
