import KnotHolonomy.ContractRevision20261020.PositiveWeightMetricBases

/-! Reconstruction in the original tangent and adjoint fibers. The finite
coefficient array is expanded using the actual inverse-Gram frame basis. -/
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
  (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V (𝓡 n)]
  (g : SmoothMetric (n := n) M) {r : ℕ} (b : Module.Basis (Fin r) ℝ F)

theorem actualMetricBasis_coord_frame (q : M) (i j : Fin n) :
    (actualMetricBasis g q).coord i (metricFrame g q j) = if i = j then 1 else 0 := by
  rw [← actualMetricBasis_apply, Module.Basis.coord_apply, Module.Basis.repr_self]
  simp only [Finsupp.single_apply]
  split_ifs <;> simp_all

theorem actualMetricBasis_coordCLM_frame (q : M) (i j : Fin n) :
    ((actualMetricBasis g q).coord i).toContinuousLinearMap (metricFrame g q j) =
      if i = j then 1 else 0 := by
  change (actualMetricBasis g q).coord i (metricFrame g q j) = _
  exact actualMetricBasis_coord_frame g q i j

def actualTensorFromMetricCoefficients (q : M) (p : ℕ)
    (c : ((Fin p → Fin n) × Fin r) → ℝ) :
    ContinuousMultilinearMap ℝ (fun _ : Fin p => TangentSpace (𝓡 n) q) (V q) :=
  ∑ index : Fin p → Fin n,
    (((ContinuousMultilinearMap.mkPiAlgebra ℝ (Fin p) ℝ).compContinuousLinearMap
      (fun j => ((actualMetricBasis g q).coord (index j)).toContinuousLinearMap)).smulRight ((actualMetricFiberEquiv F (V := V) b q).symm (fun i => c (index,i))))

theorem actualTensorFromMetricCoefficients_frame (q : M) (p : ℕ)
    (c : ((Fin p → Fin n) × Fin r) → ℝ) (k : Fin p → Fin n) :
    actualTensorFromMetricCoefficients F (V := V) g b q p c (fun j => metricFrame g q (k j)) =
      (actualMetricFiberEquiv F (V := V) b q).symm (fun i => c (k,i)) := by
  classical
  simp only [actualTensorFromMetricCoefficients, ContinuousMultilinearMap.sum_apply,
    ContinuousMultilinearMap.smulRight_apply,
    ContinuousMultilinearMap.compContinuousLinearMap_apply,
    ContinuousMultilinearMap.mkPiAlgebra_apply,
    actualMetricBasis_coordCLM_frame]
  rw [Finset.sum_eq_single k]
  · simp
  · intro index _ hindex
    have hne : ∃ j, index j ≠ k j := by
      by_contra h
      apply hindex
      funext j
      exact not_not.mp (not_exists.mp h j)
    obtain ⟨j, hj⟩ := hne
    have hz : (∏ l, if index l = k l then (1 : ℝ) else 0) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j) (if_neg hj)
    rw [hz, zero_smul]
  · simp

theorem actualTensorFromMetricCoefficients_coefficients (q : M) (p : ℕ)
    (c : ((Fin p → Fin n) × Fin r) → ℝ) (index : Fin p → Fin n) (i : Fin r) :
    metricFiberCoefficient F b q
      (actualTensorFromMetricCoefficients F (V := V) g b q p c
        (fun j => metricFrame g q (index j))) i = c (index,i) := by
  rw [actualTensorFromMetricCoefficients_frame, ← actualMetricFiberEquiv_apply]
  exact congrFun ((actualMetricFiberEquiv F (V := V) b q).apply_symm_apply
    (fun l => c (index,l))) i

theorem actualWeightedTensor_pointwise_injective {p : ℕ}
    (weight : M → ℝ) (q : M) (hw : weight q ≠ 0)
    (a c : Tensor (n := n) (V := V) p)
    (h : CovariantWeakSobolev.weightedTensor F g b weight a q =
      CovariantWeakSobolev.weightedTensor F g b weight c q) : a q = c q := by
  apply tensor_eq_of_metricFrame_eq g q
  intro index
  apply actualMetricFiberCoefficient_injective F b q
  funext i
  have hi := congrArg (fun t => t (index,i)) h
  change weight q * metricFiberCoefficient F b q (a q (fun j => metricFrame g q (index j))) i =
    weight q * metricFiberCoefficient F b q (c q (fun j => metricFrame g q (index j))) i at hi
  exact mul_left_cancel₀ hw hi

theorem actualWeightedTensor_one_surjective (p : ℕ) :
    Function.Surjective (CovariantWeakSobolev.weightedTensor F g b (fun _ => 1)
      (p := p) (V := V)) := by
  intro c
  refine ⟨fun q => actualTensorFromMetricCoefficients F (V := V) g b q p (c q), ?_⟩
  funext q
  ext ⟨index,i⟩
  change 1 * metricFiberCoefficient F b q
    (actualTensorFromMetricCoefficients F (V := V) g b q p (c q)
      (fun j => metricFrame g q (index j))) i = c q (index,i)
  rw [one_mul, actualTensorFromMetricCoefficients_coefficients]

end KnotHolonomy.ContractRevision20261020.NativeMetricCoordinates
