import KnotHolonomy.ContractRevision20261020.NativeAllTensorIntrinsicNorm
import KnotHolonomy.ContractRevision20261020.NativeMetricPullbackEnergyBound

/-! The original tensor norm in one common genuine tangent pullback,
in every rank. The same linear map determines its Gram matrix and all
covariant slots, and the same fiber isometry transports every value. -/
noncomputable section
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold BigOperators Matrix InnerProductSpace
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.ContractRevision20261020.NativeMetricPullbackTensorNorm
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 CovariantSobolev NativeMetricCoordinates

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Model 4) M]
  [IsManifold (𝓡 4) ∞ M] (g : SmoothMetric (n := 4) M) (q : M)

theorem actualMetricPullback_bijective_of_positive
    (L : Model 4 →ₗ[ℝ] TangentSpace (𝓡 4) q)
    (hL : ∀ v : Model 4, v ≠ 0 → 0 < g.tensor q (L v) (L v)) : Bijective L := by
  have hi : Injective L := by
    intro v w hvw
    by_contra hne
    have hz : L (v-w) = 0 := by rw [map_sub,hvw,sub_self]
    have hp := hL (v-w) (sub_ne_zero.mpr hne)
    exact (lt_irrefl (0 : ℝ)) (by
      simpa only [hz,map_zero,ContinuousLinearMap.zero_apply] using hp)
  letI : FiniteDimensional ℝ (TangentSpace (𝓡 4) q) :=
    Module.Finite.of_basis (actualMetricBasis g q)
  have hdim : Module.finrank ℝ (Model 4) = Module.finrank ℝ (TangentSpace (𝓡 4) q) := by
    rw [Module.finrank_eq_card_basis (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis,
      Module.finrank_eq_card_basis (actualMetricBasis g q)]
  exact ⟨hi,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hi⟩

def actualTangentPullbackGram (L : Model 4 →ₗ[ℝ] TangentSpace (𝓡 4) q) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  fun i j => g.tensor q (L (EuclideanSpace.basisFun (Fin 4) ℝ i))
    (L (EuclideanSpace.basisFun (Fin 4) ℝ j))

variable (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V (𝓡 4)] {r : ℕ}
  (basis : Module.Basis (Fin r) ℝ F)
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

theorem actualWeightedTensor_norm_sq_of_pullback {p : ℕ}
    (T : Tensor (n := 4) (V := V) p)
    (L : Model 4 →ₗ[ℝ] TangentSpace (𝓡 4) q) (hL : Bijective L)
    (I : V q ≃ₗᵢ[ℝ] W)
    (C : ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) W)
    (hC : ∀ v : Fin p → Model 4, C v = I (T q (fun j => L (v j)))) :
    ‖CovariantWeakSobolev.weightedTensor F g basis (fun _ => 1) T q‖^2 =
      ∑ i : Fin p → Fin 4, ∑ k : Fin p → Fin 4,
        (∏ j : Fin p, (actualTangentPullbackGram g q L)⁻¹ (i j) (k j)) *
          ⟪C (fun j => EuclideanSpace.basisFun (Fin 4) ℝ (i j)),
            C (fun j => EuclideanSpace.basisFun (Fin 4) ℝ (k j))⟫_ℝ := by
  let b : Module.Basis (Fin 4) ℝ (TangentSpace (𝓡 4) q) :=
    (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.map (LinearEquiv.ofBijective L hL)
  have hGram : (actualMetricBilinear g q).toMatrix b = actualTangentPullbackGram g q L := by
    ext i j
    rw [LinearMap.BilinForm.toMatrix_apply]
    rfl
  rw [actualWeightedTensor_norm_sq_in_basis F g basis T q b,hGram]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro k _
  congr 1
  rw [hC,hC,I.inner_map_map]
  rfl

#print axioms actualMetricPullback_bijective_of_positive
#print axioms actualWeightedTensor_norm_sq_of_pullback

end KnotHolonomy.ContractRevision20261020.NativeMetricPullbackTensorNorm
