import KnotHolonomy.ContractRevision20261020.NativeMetricPullbackEnergyBound
import KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev

/-!
UNVERIFIED DRAFT. All-rank pointwise upper bound of the revised intrinsic
tensor norm from one genuine common tangent pullback and its actual lower
metric bound. This extends the previously verified rank-two calculation to
every ordered tensor rank. Only pointwise scalar norm equality is reused;
no assertion about the old preferred-coordinate vector's measurability is
made or used.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold BigOperators

namespace KnotHolonomy.ContractRevision20261021.IntrinsicTensorPullbackBound
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 CovariantSobolev
open KnotHolonomy.ContractRevision20261020.NativeMetricPullbackEnergyBound
open KnotHolonomy.ContractRevision20261020.NativeMetricCoordinates

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Model 4) M]
  [IsManifold (𝓡 4) ∞ M] [SecondCountableTopology M]
  (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [∀ x, NormedAddCommGroup (V x)]
  [∀ x, InnerProductSpace ℝ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V (𝓡 4)]
  (g : SmoothMetric (n := 4) M) {r : ℕ} (basis : Module.Basis (Fin r) ℝ F)
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Every tangent slot is pulled back through the same L, and every value
through the same actual fiber isometry I. B bounds that same lifted tensor. -/
theorem actualTensor_norm_bound_of_pullback {p : ℕ}
    (T : Tensor (n := 4) (V := V) p) (q : M)
    (L : Model 4 →ₗ[ℝ] TangentSpace (𝓡 4) q)
    (I : V q ≃ₗᵢ[ℝ] W)
    (C : ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) W)
    (hC : ∀ v : Fin p → Model 4, C v = I (T q (fun j => L (v j))))
    (c : ℝ) (hc : 0 < c)
    (hL : ∀ v : Model 4, c * ‖v‖ ^ 2 ≤ g.tensor q (L v) (L v))
    (B : ℝ) (hB : ‖C‖ ≤ B) :
    ‖KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev.weightedTensor
      F g basis (fun _ => 1) T q‖ ≤
      ((4 : ℝ) ^ p + 1) * (B * (1+c⁻¹)^p) := by
  obtain ⟨v,hv,hvbound⟩ := actualMetricFrame_pullback_bound g q L c hc hL
  have hBn : 0 ≤ B := (norm_nonneg C).trans hB
  have hA : 0 ≤ B * (1+c⁻¹)^p := by positivity
  have hbound (index : Fin p → Fin 4) :
      ‖T q (fun j => metricFrame g q (index j))‖ ≤ B * (1+c⁻¹)^p := by
    have hvec : (fun j : Fin p => L (v (index j))) =
        (fun j : Fin p => metricFrame g q (index j)) :=
      funext (fun j => hv (index j))
    have he := congrArg norm (hC (fun j => v (index j)))
    rw [hvec,I.norm_map] at he
    rw [← he]
    have hp := ContinuousMultilinearMap.le_mul_prod_of_opNorm_le_of_le
      (m := fun j : Fin p => v (index j))
      (b := fun _ : Fin p => 1+c⁻¹) hB (fun j => hvbound (index j))
    simpa only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] using hp
  have hs :
      ‖KnotHolonomy.FullContracts20261013.CovariantWeakSobolev.weightedTensor
        F g basis (fun _ => 1) T q‖^2 ≤
        (4 : ℝ)^p * (B * (1+c⁻¹)^p)^2 := by
    rw [actualWeightedTensor_norm_sq]
    calc
      _ ≤ ∑ _index : Fin p → Fin 4, (B * (1+c⁻¹)^p)^2 := by
        apply Finset.sum_le_sum
        intro index hi
        exact (sq_le_sq₀ (norm_nonneg _) hA).mpr (hbound index)
      _ = _ := by
        simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fun,
          Fintype.card_fin,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat]
  have hN : 0 ≤ (4 : ℝ)^p := pow_nonneg (by norm_num) _
  have hN' : (4 : ℝ)^p ≤ ((4 : ℝ)^p+1)^2 := by
    nlinarith [sq_nonneg ((4 : ℝ)^p)]
  have hbig : (4 : ℝ)^p * (B * (1+c⁻¹)^p)^2 ≤
      (((4 : ℝ)^p+1) * (B * (1+c⁻¹)^p))^2 := by
    nlinarith [mul_le_mul_of_nonneg_right hN' (sq_nonneg (B * (1+c⁻¹)^p))]
  rw [KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev.weightedTensor_norm_eq_original]
  exact (sq_le_sq₀ (norm_nonneg _)
    (mul_nonneg (by positivity) hA)).mp (hs.trans hbig)

#print axioms actualTensor_norm_bound_of_pullback

end KnotHolonomy.ContractRevision20261021.IntrinsicTensorPullbackBound
