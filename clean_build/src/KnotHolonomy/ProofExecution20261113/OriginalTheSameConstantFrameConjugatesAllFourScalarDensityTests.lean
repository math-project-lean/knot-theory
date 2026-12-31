import KnotHolonomy.ProofExecution20261113.OriginalAnAffineCenterTransportsAllFourActualWeakTestsWithOneJacobian

noncomputable section

open Set Filter Function MeasureTheory
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofExecution20261113
open OriginalASDRegularSourcePRO002HigherFullAxisSignedPrincipal
open scoped _root_.Topology ContDiff BigOperators Matrix.Norms.Elementwise Matrix

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 12000
set_option maxHeartbeats 10000000

namespace KnotHolonomy.ProofExecution20261113.OriginalTheSameConstantFrameConjugatesAllFourScalarDensityTests

private theorem direction_in_frame (L : V →L[ℝ] ℝ) (v : V) :
    L v = ∑ i, v.ofLp i * L (EuclideanSpace.basisFun (Fin 4) ℝ i) := by
  let b := EuclideanSpace.basisFun (Fin 4) ℝ
  have hv : ∑ i, v.ofLp i • b i = v := by
    simpa only [b, EuclideanSpace.basisFun_repr] using b.sum_repr v
  calc
    L v = L (∑ i, v.ofLp i • b i) := congrArg L hv.symm
    _ = _ := by simp only [map_sum, map_smul, smul_eq_mul, b]

private theorem weighted_pair
    (μ : Measure V) (X : V → Fin 4 → ℝ) (D : Fin 4 → V → ℝ)
    (h : ∀ i j, Integrable (fun z => X z i * D j z) μ)
    (u v : Fin 4 → ℝ) :
    let g := fun z => (∑ i, u i * X z i) * (∑ j, v j * D j z)
    Integrable g μ ∧
      (∫ z, g z ∂μ) = ∑ i, ∑ j, (u i * v j) * ∫ z, X z i * D j z ∂μ := by
  intro g
  let F := fun i j z => (u i * v j) * (X z i * D j z)
  have hF (i j : Fin 4) : Integrable (F i j) μ :=
    (h i j).const_mul (u i * v j)
  have hrow (i : Fin 4) : Integrable (fun z => ∑ j, F i j z) μ :=
    integrable_finsetSum Finset.univ (f := F i) (fun j _ => hF i j)
  have hg : g = fun z => ∑ i, ∑ j, F i j z := by
    funext z
    dsimp only [g]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    exact mul_mul_mul_comm (u i) (X z i) (v j) (D j z)
  rw [hg]
  refine ⟨integrable_finsetSum Finset.univ (f := fun i z => ∑ j, F i j z)
    (fun i _ => hrow i), ?_⟩
  rw [integral_finsetSum Finset.univ (f := fun i z => ∑ j, F i j z)
    (fun i _ => hrow i)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum Finset.univ (f := F i) (fun j _ => hF i j)]
  refine Finset.sum_congr rfl fun j _ => ?_
  exact integral_const_mul (u i * v j) (fun z => X z i * D j z)

private theorem paired_curl
    (μ : Measure V) (X : V → Fin 4 → ℝ) (D : Fin 4 → V → ℝ)
    (h : ∀ i j, Integrable (fun z => X z i * D j z) μ ∧
      (∫ z, X z i * D j z ∂μ) = ∫ z, X z j * D i z ∂μ)
    (u v : Fin 4 → ℝ) :
    let g := fun z => (∑ i, u i * X z i) * (∑ j, v j * D j z)
    let k := fun z => (∑ i, v i * X z i) * (∑ j, u j * D j z)
    Integrable g μ ∧ (∫ z, g z ∂μ) = ∫ z, k z ∂μ := by
  intro g k
  have huv := weighted_pair μ X D (fun i j => (h i j).1) u v
  have hvu := weighted_pair μ X D (fun i j => (h i j).1) v u
  refine ⟨huv.1, huv.2.trans (Eq.trans ?_ hvu.2.symm)⟩
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [(h i j).2, mul_comm (u i) (v j)]

private theorem recover_row (P : G4) (hp : IsUnit P.det) (X : Fin 4 → ℝ) :
    (P⁻¹)ᵀ *ᵥ (Pᵀ *ᵥ X) = X := by
  rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, Matrix.mul_nonsing_inv P hp,
    Matrix.transpose_one, Matrix.one_mulVec]

private theorem density_dot (A : G4) (X D : Fin 4 → ℝ) :
    (∑ j, ∑ i, A j i * X i * D j) = (A *ᵥ X) ⬝ᵥ D := by
  change _ = ∑ j, (∑ i, A j i * X i) * D j
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_mul]

private theorem density_frame (P : G4) (hp : IsUnit P.det)
    (A : G4) (X D : Fin 4 → ℝ) :
    (∑ j, ∑ i, (P⁻¹ * A * (P⁻¹)ᵀ) j i * (Pᵀ *ᵥ X) i * (Pᵀ *ᵥ D) j) =
      ∑ j, ∑ i, A j i * X i * D j := by
  rw [density_dot, density_dot, ← Matrix.mulVec_mulVec, recover_row P hp,
    Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv_cancel_left P A hp]

theorem the_same_constant_frame_conjugates_all_four_scalar_density_tests :
    ∀ (U Z : Set V) (A : V → G4) (X : V → Fin 4 → ℝ),
    let μ := (volume : Measure V).restrict U
    (∀ i, MemLp (fun z => X z i) 2 μ) →
    let b := EuclideanSpace.basisFun (Fin 4) ℝ
    let d := fun (f : V → ℝ) (j : Fin 4) (z : V) => fderiv ℝ f z (b j)
    (∀ f : V → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f → tsupport f ⊆ U \ Z →
      (∀ i j : Fin 4, Integrable (fun z => X z i * d f j z) μ ∧
        (∫ z, X z i * d f j z ∂μ) = ∫ z, X z j * d f i z ∂μ) ∧
      (let g := fun z => ∑ j, ∑ i, A z j i * X z i * d f j z;
       Integrable g μ ∧ (∫ z, g z ∂μ) = 0)) →
    ∀ J : V ≃L[ℝ] V,
    let E := fun j : Fin 4 => J (b j)
    let P : G4 := fun i j => (E j).ofLp i
    let B := fun z => P⁻¹ * A z * (P⁻¹)ᵀ
    let Y := fun (z : V) (j : Fin 4) => ∑ i, P i j * X z i
    IsUnit P.det →
    (∀ i, MemLp (fun z => Y z i) 2 μ) ∧
    (∀ z i, X z i = ∑ k, P⁻¹ k i * Y z k) ∧
    let D := fun (f : V → ℝ) (j : Fin 4) (z : V) => fderiv ℝ f z (E j)
    (∀ f : V → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f → tsupport f ⊆ U \ Z →
      (∀ i j : Fin 4, Integrable (fun z => Y z i * D f j z) μ ∧
        (∫ z, Y z i * D f j z ∂μ) = ∫ z, Y z j * D f i z ∂μ) ∧
      (let g := fun z => ∑ j, ∑ i, B z j i * Y z i * D f j z;
       Integrable g μ ∧ (∫ z, g z ∂μ) = 0)) := by
  intro U Z A X μ hX b d h J E P B Y hp
  refine ⟨?_, ?_, ?_⟩
  · intro j
    exact memLp_finsetSum Finset.univ (f := fun i z => P i j * X z i)
      (fun i _ => (hX i).const_mul (P i j))
  · intro z i
    exact congrFun (recover_row P hp (X z)).symm i
  intro D f hf hc hs
  obtain ⟨hcurl, hdiv⟩ := h f hf hc hs
  have hd (j : Fin 4) (z : V) : D f j z = ∑ i, P i j * d f i z :=
    direction_in_frame (fderiv ℝ f z) (E j)
  constructor
  · intro i j
    have he (k : Fin 4) : D f k = fun z => ∑ a, P a k * d f a z := funext (hd k)
    rw [he j, he i]
    exact paired_curl μ X (d f) hcurl (fun a => P a i) (fun a => P a j)
  · let g := fun z => ∑ j, ∑ i, B z j i * Y z i * D f j z
    change Integrable g μ ∧ (∫ z, g z ∂μ) = 0
    have hg : g = fun z => ∑ j, ∑ i, A z j i * X z i * d f j z := by
      funext z
      simp only [g, hd]
      exact density_frame P hp (A z) (X z) (fun j => d f j z)
    rw [hg]
    exact hdiv

private theorem checkedExpected :
  ∀ (U Z : Set V) (A : V → G4) (X : V → Fin 4 → ℝ),
    let μ := (volume : Measure V).restrict U
    (∀ i, MemLp (fun z => X z i) 2 μ) →
    let b := EuclideanSpace.basisFun (Fin 4) ℝ
    let d := fun (f : V → ℝ) (j : Fin 4) (z : V) => fderiv ℝ f z (b j)
    (∀ f : V → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f → tsupport f ⊆ U \ Z →
      (∀ i j : Fin 4, Integrable (fun z => X z i * d f j z) μ ∧
        (∫ z, X z i * d f j z ∂μ) = ∫ z, X z j * d f i z ∂μ) ∧
      (let g := fun z => ∑ j, ∑ i, A z j i * X z i * d f j z;
       Integrable g μ ∧ (∫ z, g z ∂μ) = 0)) →
    ∀ J : V ≃L[ℝ] V,
    let E := fun j : Fin 4 => J (b j)
    let P : G4 := fun i j => (E j).ofLp i
    let B := fun z => P⁻¹ * A z * (P⁻¹)ᵀ
    let Y := fun (z : V) (j : Fin 4) => ∑ i, P i j * X z i
    IsUnit P.det →
    (∀ i, MemLp (fun z => Y z i) 2 μ) ∧
    (∀ z i, X z i = ∑ k, P⁻¹ k i * Y z k) ∧
    let D := fun (f : V → ℝ) (j : Fin 4) (z : V) => fderiv ℝ f z (E j)
    (∀ f : V → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f → tsupport f ⊆ U \ Z →
      (∀ i j : Fin 4, Integrable (fun z => Y z i * D f j z) μ ∧
        (∫ z, Y z i * D f j z ∂μ) = ∫ z, Y z j * D f i z ∂μ) ∧
      (let g := fun z => ∑ j, ∑ i, B z j i * Y z i * D f j z;
       Integrable g μ ∧ (∫ z, g z ∂μ) = 0)) := the_same_constant_frame_conjugates_all_four_scalar_density_tests

end KnotHolonomy.ProofExecution20261113.OriginalTheSameConstantFrameConjugatesAllFourScalarDensityTests
