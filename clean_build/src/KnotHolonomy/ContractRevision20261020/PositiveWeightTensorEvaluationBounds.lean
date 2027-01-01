import KnotHolonomy.ContractRevision20261020.PositiveWeightTensorNorms

/-! Pointwise estimates for literal native tensors in every rank.  The
coefficient norm is the original weightedTensor norm with weight one, and
the tangent norms are computed from the original smooth metric. -/
noncomputable section
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold BigOperators Matrix MatrixOrder Matrix.Norms.L2Operator
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.ContractRevision20261020.NativeMetricCoordinates
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 CovariantSobolev

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Model n) M]
  [IsManifold (𝓡 n) ∞ M]

theorem actualMetricBasis_repr_sq_sum (g : SmoothMetric (n := n) M) (q : M)
    (v : TangentSpace (𝓡 n) q) :
    (∑ i : Fin n, ((actualMetricBasis g q).repr v i)^2) = g.tensor q v v := by
  have hm : (actualMetricBilinear g q).toMatrix (actualMetricBasis g q) = 1 := by
    ext i j
    rw [LinearMap.BilinForm.toMatrix_apply]
    change g.tensor q (actualMetricBasis g q i) (actualMetricBasis g q j) = _
    simpa only [actualMetricBasis_apply, Matrix.one_apply] using actualMetricFrameIdentityGoal g q i j
  have h := (actualMetricBilinear g q).apply_eq_dotProduct_toMatrix_mulVec
    (actualMetricBasis g q) v v
  rw [hm, Matrix.one_mulVec] at h
  change g.tensor q v v = _ at h
  simpa only [dotProduct, pow_two] using h.symm

theorem actualMetricBasis_repr_abs_le (g : SmoothMetric (n := n) M) (q : M)
    (v : TangentSpace (𝓡 n) q) (i : Fin n) :
    |(actualMetricBasis g q).repr v i| ≤ Real.sqrt (g.tensor q v v) := by
  have hg : 0 ≤ g.tensor q v v := by
    rw [← actualMetricBasis_repr_sq_sum]
    exact Finset.sum_nonneg (fun j _ => sq_nonneg _)
  have hi : ((actualMetricBasis g q).repr v i)^2 ≤ g.tensor q v v := by
    rw [← actualMetricBasis_repr_sq_sum]
    exact Finset.single_le_sum (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  nlinarith [Real.sq_sqrt hg, Real.sqrt_nonneg (g.tensor q v v),
    abs_nonneg ((actualMetricBasis g q).repr v i), sq_abs ((actualMetricBasis g q).repr v i)]

variable (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V (𝓡 n)]
  (g : SmoothMetric (n := n) M) {r : ℕ} (b : Module.Basis (Fin r) ℝ F)

theorem actualMetricFrame_tensor_norm_le {p : ℕ} (a : Tensor (n := n) (V := V) p)
    (q : M) (index : Fin p → Fin n) :
    ‖a q (fun j => metricFrame g q (index j))‖ ≤
      ‖CovariantWeakSobolev.weightedTensor F g b (fun _ => 1) a q‖ := by
  have hs : ‖a q (fun j => metricFrame g q (index j))‖^2 ≤
      ‖CovariantWeakSobolev.weightedTensor F g b (fun _ => 1) a q‖^2 := by
    rw [actualWeightedTensor_norm_sq]
    exact Finset.single_le_sum
      (f := fun j : Fin p → Fin n => ‖a q (fun k => metricFrame g q (j k))‖^2)
      (fun j _ => sq_nonneg _) (Finset.mem_univ index)
  nlinarith [norm_nonneg (a q (fun j => metricFrame g q (index j))),
    norm_nonneg (CovariantWeakSobolev.weightedTensor F g b (fun _ => 1) a q)]

theorem actualTensor_metricBasis_expansion {p : ℕ} (a : Tensor (n := n) (V := V) p)
    (q : M) (v : Fin p → TangentSpace (𝓡 n) q) :
    a q v = ∑ index : Fin p → Fin n,
      (∏ j : Fin p, (actualMetricBasis g q).repr (v j) (index j)) •
        a q (fun j => metricFrame g q (index j)) := by
  calc
    a q v = a q (fun j => ∑ i : Fin n,
        (actualMetricBasis g q).repr (v j) i • actualMetricBasis g q i) := by
      congr 1
      funext j
      exact ((actualMetricBasis g q).sum_repr (v j)).symm
    _ = _ := by
      change (a q).toMultilinearMap (fun j => ∑ i : Fin n,
        (actualMetricBasis g q).repr (v j) i • actualMetricBasis g q i) = _
      rw [MultilinearMap.map_sum]
      simp only [MultilinearMap.map_smul_univ, ContinuousMultilinearMap.coe_coe,
        actualMetricBasis_apply]

/-- A uniform formula independent of the moving preferred-frame selector.
Its right-hand side depends on the original metric values of the vectors. -/
theorem actualTensor_evaluation_norm_le {p : ℕ} (a : Tensor (n := n) (V := V) p)
    (q : M) (v : Fin p → TangentSpace (𝓡 n) q) :
    ‖a q v‖ ≤
      (∑ _index : Fin p → Fin n, ∏ j : Fin p, Real.sqrt (g.tensor q (v j) (v j))) *
        ‖CovariantWeakSobolev.weightedTensor F g b (fun _ => 1) a q‖ := by
  rw [actualTensor_metricBasis_expansion (g := g)]
  calc
    _ ≤ ∑ index : Fin p → Fin n,
        ‖(∏ j : Fin p, (actualMetricBasis g q).repr (v j) (index j)) •
          a q (fun j => metricFrame g q (index j))‖ := norm_sum_le _ _
    _ ≤ ∑ index : Fin p → Fin n,
        (∏ j : Fin p, |(actualMetricBasis g q).repr (v j) (index j)|) *
          ‖CovariantWeakSobolev.weightedTensor F g b (fun _ => 1) a q‖ := by
      apply Finset.sum_le_sum
      intro index _
      rw [norm_smul, Real.norm_eq_abs, Finset.abs_prod]
      exact mul_le_mul_of_nonneg_left (actualMetricFrame_tensor_norm_le F g b a q index)
        (Finset.prod_nonneg (fun j _ => abs_nonneg _))
    _ ≤ ∑ _index : Fin p → Fin n,
        (∏ j : Fin p, Real.sqrt (g.tensor q (v j) (v j))) *
          ‖CovariantWeakSobolev.weightedTensor F g b (fun _ => 1) a q‖ := by
      apply Finset.sum_le_sum
      intro index _
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      exact Finset.prod_le_prod₀ (fun j _ => abs_nonneg _)
        (fun j _ => actualMetricBasis_repr_abs_le g q (v j) (index j))
    _ = _ := (Finset.sum_mul _ _ _).symm

end KnotHolonomy.ContractRevision20261020.NativeMetricCoordinates
