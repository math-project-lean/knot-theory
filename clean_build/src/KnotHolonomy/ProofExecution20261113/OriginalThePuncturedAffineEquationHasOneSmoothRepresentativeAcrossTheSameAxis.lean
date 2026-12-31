import KnotHolonomy.ProofExecution20261113.OriginalOneOrthogonalSplitRemovesOnlyTheActualAffineAxisFromTheTwelveRows
import KnotHolonomy.ProofExecution20261113.OriginalTheSameActualSignedEquationHasAllOrdersAfterOneRestriction
import KnotHolonomy.ProofExecution20261113.OriginalTheReflectedZeroWordIsOneSmoothRepresentativeOnASingleWindow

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

open OriginalOneOrthogonalSplitRemovesOnlyTheActualAffineAxisFromTheTwelveRows
open OriginalTheSameActualSignedEquationHasAllOrdersAfterOneRestriction
open OriginalTheReflectedZeroWordIsOneSmoothRepresentativeOnASingleWindow

namespace KnotHolonomy.ProofExecution20261113.OriginalThePuncturedAffineEquationHasOneSmoothRepresentativeAcrossTheSameAxis

theorem the_punctured_affine_equation_has_one_smooth_representative_across_the_same_axis :
  ∀ (c : V) (L : V ≃L[ℝ] V), ASDGeometry.normalProjection c = 0 →
    let Z := {x : V | ASDGeometry.normalProjection (c + L x) = 0}
    ∀ (r : ℝ) (_hr : 0 < r) (s : ℝ) (_hs : s = 1 ∨ s = -1)
    (A : V → Fin 4 → End) (B : V → End)
    (Y' f'c : V → C),
    let O₀ := Metric.ball (0 : V) (4 * r)
    let μ₀ := (volume : Measure V).restrict O₀
    let b := EuclideanSpace.basisFun (Fin 4) ℝ
    (∀ j, ContDiffOn ℝ ∞ (fun z => A z j) O₀) →
    ContDiffOn ℝ ∞ B O₀ →
    Metric.closedBall (0 : V) (4 * r) ⊆
      {z : V | ∀ i : Fin 4, z.ofLp i ∈ Set.Ioo (-Real.pi) Real.pi} →
    (∀ z ∈ Metric.closedBall (0 : V) (4 * r), ∀ j,
      ‖A z j - signedPrincipal 1 s j‖ ≤ 1 / 16) →
    MemLp Y' 2 μ₀ → MemLp f'c 2 μ₀ →
    ContDiffOn ℝ ∞ f'c O₀ →
    (∀ v : V → C, ContDiff ℝ ∞ v → HasCompactSupport v → tsupport v ⊆ O₀ \ Z →
      let g := fun z : V => ⟪(∑ j, A z j (fderiv ℝ v z (b j))) + B z (v z), Y' z⟫_ℝ
      let a := fun z : V => ⟪v z, f'c z⟫_ℝ
      Integrable g μ₀ ∧ Integrable a μ₀ ∧ (∫ z, g z ∂μ₀) = ∫ z, a z ∂μ₀) →
    μ₀ Z = 0 ∧ ∃ t > 0, t < r ∧
      let O := Metric.ball (0 : V) t
      ∃ f : V → C, f =ᵐ[(volume : Measure V).restrict O] Y' ∧ ContDiffOn ℝ ∞ f O ∧
        (ContinuousOn Y' (O \ Z) → Set.EqOn f Y' (O \ Z)) := by
  intro c L hc Z r hr s hs A B Y' f'c O₀ μ₀ b hA hB hbox hsmall hY hF hFc htest
  have hO₀ : IsOpen O₀ := Metric.isOpen_ball
  have hz : (0 : V) ∈ O₀ := Metric.mem_ball_self (by positivity : 0 < 4 * r)
  obtain ⟨hnull, hfull, _, _⟩ :=
    one_orthogonal_split_removes_only_the_actual_affine_axis_from_the_twelve_rows
      c L hc O₀ hO₀ A B Y' f'c (fun j => (hA j).continuousOn) hB.continuousOn hY hF htest
  obtain ⟨u, hu, hur, _, hjets⟩ :=
    same_actual_signed_equation_has_all_orders_after_one_restriction
      r hr s hs A B Y' f'c hA hB hbox hsmall hY hF hfull O₀ f'c hO₀ hz hFc
      Filter.EventuallyEq.rfl
  obtain ⟨t, ht, htu, f, heq, hsm, _⟩ :=
    the_reflected_zero_word_is_one_smooth_representative_on_a_single_window u hu Y' hjets
  refine ⟨hnull, t, ht, htu.trans_le hur, f, heq, hsm, ?_⟩
  intro hYcont
  let O := Metric.ball (0 : V) t
  have hZ : IsClosed Z :=
    isClosed_eq (ASDGeometry.normalProjection.continuous.comp
      (continuous_const.add L.continuous)) continuous_const
  have hopen : IsOpen (O \ Z) := Metric.isOpen_ball.sdiff hZ
  have hsub : O \ Z ⊆ O := fun _ h => h.1
  have heq' : f =ᵐ[(volume : Measure V).restrict (O \ Z)] Y' :=
    ae_mono (Measure.restrict_mono hsub le_rfl) heq
  exact Measure.eqOn_open_of_ae_eq (μ := (volume : Measure V)) heq' hopen
    (hsm.continuousOn.mono hsub) hYcont

private theorem checkedExpected :
  ∀ (c : V) (L : V ≃L[ℝ] V), ASDGeometry.normalProjection c = 0 →
    let Z := {x : V | ASDGeometry.normalProjection (c + L x) = 0}
    ∀ (r : ℝ) (_hr : 0 < r) (s : ℝ) (_hs : s = 1 ∨ s = -1)
    (A : V → Fin 4 → End) (B : V → End)
    (Y' f'c : V → C),
    let O₀ := Metric.ball (0 : V) (4 * r)
    let μ₀ := (volume : Measure V).restrict O₀
    let b := EuclideanSpace.basisFun (Fin 4) ℝ
    (∀ j, ContDiffOn ℝ ∞ (fun z => A z j) O₀) →
    ContDiffOn ℝ ∞ B O₀ →
    Metric.closedBall (0 : V) (4 * r) ⊆
      {z : V | ∀ i : Fin 4, z.ofLp i ∈ Set.Ioo (-Real.pi) Real.pi} →
    (∀ z ∈ Metric.closedBall (0 : V) (4 * r), ∀ j,
      ‖A z j - signedPrincipal 1 s j‖ ≤ 1 / 16) →
    MemLp Y' 2 μ₀ → MemLp f'c 2 μ₀ →
    ContDiffOn ℝ ∞ f'c O₀ →
    (∀ v : V → C, ContDiff ℝ ∞ v → HasCompactSupport v → tsupport v ⊆ O₀ \ Z →
      let g := fun z : V => ⟪(∑ j, A z j (fderiv ℝ v z (b j))) + B z (v z), Y' z⟫_ℝ
      let a := fun z : V => ⟪v z, f'c z⟫_ℝ
      Integrable g μ₀ ∧ Integrable a μ₀ ∧ (∫ z, g z ∂μ₀) = ∫ z, a z ∂μ₀) →
    μ₀ Z = 0 ∧ ∃ t > 0, t < r ∧
      let O := Metric.ball (0 : V) t
      ∃ f : V → C, f =ᵐ[(volume : Measure V).restrict O] Y' ∧ ContDiffOn ℝ ∞ f O ∧
        (ContinuousOn Y' (O \ Z) → Set.EqOn f Y' (O \ Z)) := the_punctured_affine_equation_has_one_smooth_representative_across_the_same_axis

end KnotHolonomy.ProofExecution20261113.OriginalThePuncturedAffineEquationHasOneSmoothRepresentativeAcrossTheSameAxis
