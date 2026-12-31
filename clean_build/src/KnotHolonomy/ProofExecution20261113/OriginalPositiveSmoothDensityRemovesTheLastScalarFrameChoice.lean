import KnotHolonomy.ProofExecution20261113.OriginalEveryPositiveDensityAtTheCentreSuppliesAnActualNormalisingFrame
import KnotHolonomy.ProofExecution20261113.OriginalAnOrthonormalFrameAtOnePointSufficesForAllScalarRows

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

namespace KnotHolonomy.ProofExecution20261113.OriginalPositiveSmoothDensityRemovesTheLastScalarFrameChoice

theorem positive_smooth_density_removes_the_last_scalar_frame_choice :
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
    (A x).PosDef →
    ∃ O : Set V, IsOpen O ∧ x ∈ O ∧ O ⊆ U ∧ ∃ H : V → Fin 4 → ℝ,
      (∀ i, ContDiffOn ℝ ∞ (fun z => H z i) O) ∧
      H =ᵐ[(volume : Measure V).restrict O] X := by
  intro x U Z hU hx hZ A X hA μ hX b d hw hpos
  obtain ⟨J, hp, hn⟩ :=
    OriginalEveryPositiveDensityAtTheCentreSuppliesAnActualNormalisingFrame.every_positive_density_at_the_centre_supplies_an_actual_normalising_frame
      (A x) hpos
  exact OriginalAnOrthonormalFrameAtOnePointSufficesForAllScalarRows.an_orthonormal_frame_at_one_point_suffices_for_all_scalar_rows
    x U Z hU hx hZ A X hA hX hw J hp hn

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
    (A x).PosDef →
    ∃ O : Set V, IsOpen O ∧ x ∈ O ∧ O ⊆ U ∧ ∃ H : V → Fin 4 → ℝ,
      (∀ i, ContDiffOn ℝ ∞ (fun z => H z i) O) ∧
      H =ᵐ[(volume : Measure V).restrict O] X := positive_smooth_density_removes_the_last_scalar_frame_choice

end KnotHolonomy.ProofExecution20261113.OriginalPositiveSmoothDensityRemovesTheLastScalarFrameChoice
