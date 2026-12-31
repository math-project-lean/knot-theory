import KnotHolonomy.ProofExecution20261113.OriginalTheSameConstantFrameConjugatesAllFourScalarDensityTests
import KnotHolonomy.ProofExecution20261113.OriginalThePhysicalScalarRowsAreSmoothInOneActualUnscaledNeighborhood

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

open OriginalTheSameConstantFrameConjugatesAllFourScalarDensityTests
open OriginalThePhysicalScalarRowsAreSmoothInOneActualUnscaledNeighborhood

namespace KnotHolonomy.ProofExecution20261113.OriginalAnOrthonormalFrameAtOnePointSufficesForAllScalarRows

private theorem smooth_conjugate (P : G4) {U : Set V} {A : V → G4}
    (hA : ContDiffOn ℝ ∞ A U) :
    ContDiffOn ℝ ∞ (fun z => P⁻¹ * A z * (P⁻¹)ᵀ) U := by
  apply contDiffOn_pi.mpr
  intro i
  apply contDiffOn_pi.mpr
  intro j
  change ContDiffOn ℝ ∞ (fun z => (P⁻¹ * A z * (P⁻¹)ᵀ) i j) U
  simp only [Matrix.mul_apply]
  apply ContDiffOn.sum
  intro k _
  refine ContDiffOn.mul ?_ contDiffOn_const
  apply ContDiffOn.sum
  intro l _
  exact (contDiffOn_const (c := P⁻¹ i l)).mul
    (contDiffOn_pi.mp (contDiffOn_pi.mp hA l) k)

theorem an_orthonormal_frame_at_one_point_suffices_for_all_scalar_rows :
    ∀ (x : V) (U Z : Set V), IsOpen U → x ∈ U →
    (Z = ∅ ∨ (ASDGeometry.normalProjection x = 0 ∧
      Z = {z : V | ASDGeometry.normalProjection z = 0})) →
    ∀ (A : V → G4) (X : V → Fin 4 → ℝ), ContDiffOn ℝ ∞ A U →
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
    IsUnit P.det → P⁻¹ * A x * (P⁻¹)ᵀ = 1 →
    ∃ O : Set V, IsOpen O ∧ x ∈ O ∧ O ⊆ U ∧ ∃ H : V → Fin 4 → ℝ,
      (∀ i, ContDiffOn ℝ ∞ (fun z => H z i) O) ∧
      H =ᵐ[(volume : Measure V).restrict O] X := by
  intro x U Z hU hx hZ A X hA μ hX b d hw J E P hp hnorm
  let B := fun z => P⁻¹ * A z * (P⁻¹)ᵀ
  let Y := fun (z : V) (j : Fin 4) => ∑ i, P i j * X z i
  obtain ⟨hY, hback, htest⟩ :=
    the_same_constant_frame_conjugates_all_four_scalar_density_tests
      U Z A X hX hw J hp
  obtain ⟨O, ho, hxo, hos, H, hH, he⟩ :=
    the_physical_scalar_rows_are_smooth_in_one_actual_unscaled_neighborhood
      x J U Z hU hx hZ B Y (smooth_conjugate P hA) hnorm hY htest
  let K := fun (z : V) (i : Fin 4) => ∑ k, P⁻¹ k i * H z k
  refine ⟨O, ho, hxo, hos, K, ?_, ?_⟩
  · intro i
    exact ContDiffOn.sum (s := Finset.univ) (f := fun k z => P⁻¹ k i * H z k)
      (fun k _ => (contDiffOn_const (c := P⁻¹ k i)).mul (hH k))
  · filter_upwards [he] with z hz
    funext i
    change (∑ k, P⁻¹ k i * H z k) = X z i
    rw [hz]
    exact (hback z i).symm

private theorem checkedExpected :
  ∀ (x : V) (U Z : Set V), IsOpen U → x ∈ U →
    (Z = ∅ ∨ (ASDGeometry.normalProjection x = 0 ∧
      Z = {z : V | ASDGeometry.normalProjection z = 0})) →
    ∀ (A : V → G4) (X : V → Fin 4 → ℝ), ContDiffOn ℝ ∞ A U →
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
    IsUnit P.det → P⁻¹ * A x * (P⁻¹)ᵀ = 1 →
    ∃ O : Set V, IsOpen O ∧ x ∈ O ∧ O ⊆ U ∧ ∃ H : V → Fin 4 → ℝ,
      (∀ i, ContDiffOn ℝ ∞ (fun z => H z i) O) ∧
      H =ᵐ[(volume : Measure V).restrict O] X := an_orthonormal_frame_at_one_point_suffices_for_all_scalar_rows

end KnotHolonomy.ProofExecution20261113.OriginalAnOrthonormalFrameAtOnePointSufficesForAllScalarRows
