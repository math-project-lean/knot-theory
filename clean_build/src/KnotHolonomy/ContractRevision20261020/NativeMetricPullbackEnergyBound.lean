import KnotHolonomy.ContractRevision20261020.PositiveWeightTensorNorms
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! Intrinsic scalar energy bounds through one common genuine tangent
pullback. A positive lower metric bound makes that map bijective and
controls the preimages of the original orthonormal frame. The same
fiber isometry and same lifted tensor then control all ordered entries. -/
noncomputable section
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold BigOperators
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.ContractRevision20261020.NativeMetricPullbackEnergyBound
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 CovariantSobolev NativeMetricCoordinates

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Model 4) M]
  [IsManifold (𝓡 4) ∞ M] (g : SmoothMetric (n := 4) M) (q : M)

theorem actualMetricPullback_bijective
    (L : Model 4 →ₗ[ℝ] TangentSpace (𝓡 4) q) (c : ℝ) (hc : 0 < c)
    (hL : ∀ v : Model 4, c * ‖v‖ ^ 2 ≤ g.tensor q (L v) (L v)) :
    Bijective L := by
  have hi : Injective L := by
    intro v w hvw
    have hz : L (v-w) = 0 := by rw [map_sub,hvw,sub_self]
    have hh := hL (v-w)
    simp only [hz,map_zero] at hh
    have hs : ‖v-w‖ ^ 2 ≤ 0 :=
      _root_.le_of_mul_le_mul_left (by simpa only [mul_zero] using hh) hc
    have hn : ‖v-w‖ = 0 := by
      nlinarith [norm_nonneg (v-w)]
    exact sub_eq_zero.mp (norm_eq_zero.mp hn)
  letI : FiniteDimensional ℝ (TangentSpace (𝓡 4) q) :=
    Module.Finite.of_basis (actualMetricBasis g q)
  have hdim : Module.finrank ℝ (Model 4) = Module.finrank ℝ (TangentSpace (𝓡 4) q) := by
    rw [Module.finrank_eq_card_basis (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis,
      Module.finrank_eq_card_basis (actualMetricBasis g q)]
  exact ⟨hi,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hi⟩

/-- One family consists of the preimages of the SAME original metric
frame through the SAME tangent map. -/
theorem actualMetricFrame_pullback_bound
    (L : Model 4 →ₗ[ℝ] TangentSpace (𝓡 4) q) (c : ℝ) (hc : 0 < c)
    (hL : ∀ v : Model 4, c * ‖v‖ ^ 2 ≤ g.tensor q (L v) (L v)) :
    ∃ v : Fin 4 → Model 4,
      (∀ i, L (v i) = metricFrame g q i) ∧
      ∀ i, ‖v i‖ ≤ 1 + c⁻¹ := by
  classical
  choose v hv using fun i : Fin 4 => (actualMetricPullback_bijective g q L c hc hL).2
    (metricFrame g q i)
  refine ⟨v,hv,?_⟩
  intro i
  have hm : g.tensor q (L (v i)) (L (v i)) = 1 := by
    rw [hv]
    simpa using actualMetricFrameIdentityGoal g q i i
  have hh := hL (v i)
  rw [hm] at hh
  have hs : ‖v i‖ ^ 2 ≤ c⁻¹ := by
    rw [← one_div]
    apply (le_div_iff₀ hc).mpr
    simpa only [mul_comm] using hh
  have hc' : 0 ≤ c⁻¹ := inv_nonneg.mpr hc.le
  nlinarith [sq_nonneg (‖v i‖-1),norm_nonneg (v i)]

variable (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V (𝓡 4)] {r : ℕ}
  (basis : Module.Basis (Fin r) ℝ F)
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- A scalar energy estimate for the exact original tensor. Its inputs
are a common lifted tensor and a genuine common metric lower bound;
there is no assertion about measurability of preferred coefficient vectors. -/
theorem actualTwoTensor_energy_bound_of_pullback
    (T : Tensor (n := 4) (V := V) 2)
    (L : Model 4 →ₗ[ℝ] TangentSpace (𝓡 4) q)
    (I : V q ≃ₗᵢ[ℝ] W)
    (C : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Model 4) W)
    (hC : ∀ v : Fin 2 → Model 4, C v = I (T q (fun i => L (v i))))
    (c : ℝ) (hc : 0 < c)
    (hL : ∀ v : Model 4, c * ‖v‖ ^ 2 ≤ g.tensor q (L v) (L v))
    (B : ℝ) (hB : ‖C‖ ≤ B) :
    ‖CovariantWeakSobolev.weightedTensor F g basis (fun _ => 1) T q‖ ^ 2 ≤
      16 * (B * (1+c⁻¹)^2)^2 := by
  obtain ⟨v,hv,hvbound⟩ := actualMetricFrame_pullback_bound g q L c hc hL
  have hBn : 0 ≤ B := (norm_nonneg C).trans hB
  have hbound (i j : Fin 4) :
      ‖T q ![metricFrame g q i,metricFrame g q j]‖ ≤ B * (1+c⁻¹)^2 := by
    have hvec : (fun k : Fin 2 => L (![v i,v j] k)) =
        ![metricFrame g q i,metricFrame g q j] := by
      funext k
      fin_cases k
      · exact hv i
      · exact hv j
    have he := congrArg norm (hC ![v i,v j])
    rw [hvec,I.norm_map] at he
    rw [← he]
    have hp := ContinuousMultilinearMap.le_mul_prod_of_opNorm_le_of_le
      (m := ![v i,v j]) (b := fun _ : Fin 2 => 1+c⁻¹) hB
      (by intro k; fin_cases k <;> exact hvbound _)
    simpa only [Fin.prod_univ_two,pow_two] using hp
  rw [actualWeightedTwoTensor_norm_sq]
  calc
    _ ≤ ∑ _i : Fin 4, ∑ _j : Fin 4, (B * (1+c⁻¹)^2)^2 := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro j _
      exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hBn (sq_nonneg _))).mpr (hbound i j)
    _ = _ := by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]; ring

#print axioms actualMetricPullback_bijective
#print axioms actualTwoTensor_energy_bound_of_pullback

end KnotHolonomy.ContractRevision20261020.NativeMetricPullbackEnergyBound
