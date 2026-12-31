import KnotHolonomy.ProofExecution20261113.OriginalTheScalarEllipticTestNeedsOnlyOneNormalizedMetricAtTheCenter

noncomputable section

open Set Filter Function MeasureTheory
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofExecution20261113
open OriginalASDRegularSourcePRO002HigherFullAxisSignedPrincipal
open scoped _root_.Topology ContDiff BigOperators ENNReal InnerProductSpace Matrix Matrix.Norms.Elementwise

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 24000
set_option maxHeartbeats 18000000
set_option synthInstance.maxHeartbeats 500000

open OriginalTheScalarEllipticTestNeedsOnlyOneNormalizedMetricAtTheCenter

namespace KnotHolonomy.ProofExecution20261113.OriginalOneLocalScalarDensityEquationTreatsRegularPointsAndTheDeletedAxis

theorem one_local_scalar_density_equation_treats_regular_points_and_the_deleted_axis :
  ∀ D : Set V, (D = ∅ ∨ ∃ (c : V) (L : V ≃L[ℝ] V),
      ASDGeometry.normalProjection c = 0 ∧
      D = {x : V | ASDGeometry.normalProjection (c + L x) = 0}) →
    ∀ U : Set V, IsOpen U → (0 : V) ∈ U →
    let μ₀ := (volume : Measure V).restrict U
    let b := EuclideanSpace.basisFun (Fin 4) ℝ
    ∀ A : V → G4, ContDiffOn ℝ ∞ A U → A 0 = 1 →
    ∀ X : V → Fin 4 → ℝ, (∀ i, MemLp (fun z => X z i) 2 μ₀) →
    let d := fun (f : V → ℝ) (j : Fin 4) (z : V) => fderiv ℝ f z (b j)
    (∀ f : V → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f → tsupport f ⊆ U \ D →
      (∀ i j : Fin 4, Integrable (fun z => X z i * d f j z) μ₀ ∧
        (∫ z, X z i * d f j z ∂μ₀) = ∫ z, X z j * d f i z ∂μ₀) ∧
      (let g := fun z => ∑ j, ∑ i, A z j i * X z i * d f j z;
       Integrable g μ₀ ∧ (∫ z, g z ∂μ₀) = 0)) →
    ∃ t > 0, Metric.closedBall (0 : V) t ⊆ U ∧ ∃ H : V → Fin 4 → ℝ,
      (∀ i, ContDiffOn ℝ ∞ (fun z => H z i) (Metric.ball 0 t)) ∧
      H =ᵐ[(volume : Measure V).restrict (Metric.ball 0 t)] X := by
  intro D hD U ho hu μ₀ b A ha ha0 X hx d htest
  rcases hD with hzero | ⟨c, L, hc, haxis⟩
  · refine the_scalar_elliptic_test_needs_only_one_normalized_metric_at_the_center
      0 (ContinuousLinearEquiv.refl ℝ V) (map_zero ASDGeometry.normalProjection)
      U ho hu A ha ha0 X hx ?_
    intro f hf hk hs
    apply htest f hf hk
    intro z hz
    exact ⟨(hs hz).1, by simp [hzero]⟩
  · subst D
    exact the_scalar_elliptic_test_needs_only_one_normalized_metric_at_the_center
      c L hc U ho hu A ha ha0 X hx htest

private theorem checkedExpected :
  ∀ D : Set V, (D = ∅ ∨ ∃ (c : V) (L : V ≃L[ℝ] V),
      ASDGeometry.normalProjection c = 0 ∧
      D = {x : V | ASDGeometry.normalProjection (c + L x) = 0}) →
    ∀ U : Set V, IsOpen U → (0 : V) ∈ U →
    let μ₀ := (volume : Measure V).restrict U
    let b := EuclideanSpace.basisFun (Fin 4) ℝ
    ∀ A : V → G4, ContDiffOn ℝ ∞ A U → A 0 = 1 →
    ∀ X : V → Fin 4 → ℝ, (∀ i, MemLp (fun z => X z i) 2 μ₀) →
    let d := fun (f : V → ℝ) (j : Fin 4) (z : V) => fderiv ℝ f z (b j)
    (∀ f : V → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f → tsupport f ⊆ U \ D →
      (∀ i j : Fin 4, Integrable (fun z => X z i * d f j z) μ₀ ∧
        (∫ z, X z i * d f j z ∂μ₀) = ∫ z, X z j * d f i z ∂μ₀) ∧
      (let g := fun z => ∑ j, ∑ i, A z j i * X z i * d f j z;
       Integrable g μ₀ ∧ (∫ z, g z ∂μ₀) = 0)) →
    ∃ t > 0, Metric.closedBall (0 : V) t ⊆ U ∧ ∃ H : V → Fin 4 → ℝ,
      (∀ i, ContDiffOn ℝ ∞ (fun z => H z i) (Metric.ball 0 t)) ∧
      H =ᵐ[(volume : Measure V).restrict (Metric.ball 0 t)] X := one_local_scalar_density_equation_treats_regular_points_and_the_deleted_axis

end KnotHolonomy.ProofExecution20261113.OriginalOneLocalScalarDensityEquationTreatsRegularPointsAndTheDeletedAxis
