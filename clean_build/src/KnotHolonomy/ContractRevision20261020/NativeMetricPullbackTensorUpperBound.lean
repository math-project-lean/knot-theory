import KnotHolonomy.ContractRevision20261020.PositiveWeightTensorEvaluationBounds

/-! A pointwise upper bound for the operator norm of one actual tensor
pullback in every rank. The SAME tangent map is used in all slots and
in the metric bound, and the SAME isometry transports the fiber value.
The physical norm is the original weightedTensor with weight one. -/
noncomputable section
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold BigOperators
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.ContractRevision20261020.NativeMetricPullbackTensorUpperBound
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 CovariantSobolev NativeMetricCoordinates

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Model 4) M]
  [IsManifold (𝓡 4) ∞ M]
  (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V (𝓡 4)]
  (g : SmoothMetric (n := 4) M) {r : ℕ} (basis : Module.Basis (Fin r) ℝ F)
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

theorem actualTensorPullback_opNorm_le {p : ℕ}
    (T : Tensor (n := 4) (V := V) p) (q : M)
    (L : Model 4 →ₗ[ℝ] TangentSpace (𝓡 4) q) (I : V q ≃ₗᵢ[ℝ] W)
    (C : ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) W)
    (hC : ∀ v : Fin p → Model 4, C v = I (T q (fun j => L (v j))))
    (B : ℝ) (hB : 0 ≤ B)
    (hmetric : ∀ v : Model 4, g.tensor q (L v) (L v) ≤ B * ‖v‖ ^ 2) :
    ‖C‖ ≤ ((4 : ℝ) ^ p * (Real.sqrt B) ^ p) *
      ‖CovariantWeakSobolev.weightedTensor F g basis (fun _ => 1) T q‖ := by
  apply ContinuousMultilinearMap.opNorm_le_bound (by positivity)
  intro v
  have hroot (j : Fin p) :
      Real.sqrt (g.tensor q (L (v j)) (L (v j))) ≤ Real.sqrt B * ‖v j‖ := by
    have h := Real.sqrt_le_sqrt (hmetric (v j))
    simpa only [Real.sqrt_mul hB,Real.sqrt_sq (norm_nonneg _)] using h
  have hprod : (∏ j : Fin p, Real.sqrt (g.tensor q (L (v j)) (L (v j)))) ≤
      (Real.sqrt B) ^ p * ∏ j : Fin p, ‖v j‖ := by
    calc
      _ ≤ ∏ j : Fin p, Real.sqrt B * ‖v j‖ :=
        Finset.prod_le_prod₀ (fun j _ => Real.sqrt_nonneg _) (fun j _ => hroot j)
      _ = _ := by rw [Finset.prod_mul_distrib]; simp only [Finset.prod_const,
        Finset.card_univ,Fintype.card_fin]
  calc
    ‖C v‖ = ‖T q (fun j => L (v j))‖ := by rw [hC,I.norm_map]
    _ ≤ (∑ _index : Fin p → Fin 4,
        ∏ j : Fin p, Real.sqrt (g.tensor q (L (v j)) (L (v j)))) *
          ‖CovariantWeakSobolev.weightedTensor F g basis (fun _ => 1) T q‖ :=
      actualTensor_evaluation_norm_le F g basis T q (fun j => L (v j))
    _ ≤ (∑ _index : Fin p → Fin 4, (Real.sqrt B) ^ p * ∏ j : Fin p, ‖v j‖) *
          ‖CovariantWeakSobolev.weightedTensor F g basis (fun _ => 1) T q‖ :=
      mul_le_mul_of_nonneg_right (Finset.sum_le_sum (fun _ _ => hprod)) (norm_nonneg _)
    _ = _ := by
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fun,Fintype.card_fin,
        nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat]
      ring

#print axioms actualTensorPullback_opNorm_le

end KnotHolonomy.ContractRevision20261020.NativeMetricPullbackTensorUpperBound
