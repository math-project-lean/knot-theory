import KnotHolonomy.ProofExecution20261113.OriginalTheSameAffineChartTransfersTheScalarWeakEquationsThroughTheDeletedSet
import KnotHolonomy.ProofExecution20261113.OriginalOneLocalScalarDensityEquationTreatsRegularPointsAndTheDeletedAxis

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

open OriginalTheSameAffineChartTransfersTheScalarWeakEquationsThroughTheDeletedSet
open OriginalOneLocalScalarDensityEquationTreatsRegularPointsAndTheDeletedAxis
open private affine_window_map from
  KnotHolonomy.ProofExecution20261113.OriginalAnAffineCenterTransportsAllFourActualWeakTestsWithOneJacobian

namespace KnotHolonomy.ProofExecution20261113.OriginalThePhysicalScalarRowsAreSmoothInOneActualUnscaledNeighborhood

/-- Restrict in the physical chart only after pulling back the exceptional set. -/
private theorem inverse_affine_agreement
    (x : V) (J : V ≃L[ℝ] V) (K : Set V) (hK : MeasurableSet K)
    (H X : V → Fin 4 → ℝ) :
    let φ := fun z : V => x + J z
    let ψ := fun w : V => J.symm (w - x)
    H =ᵐ[(volume : Measure V).restrict K] X ∘ φ →
    H ∘ ψ =ᵐ[(volume : Measure V).restrict (ψ ⁻¹' K)] X := by
  intro φ ψ he
  have hψ : Continuous ψ := J.symm.continuous.comp (continuous_id.sub continuous_const)
  have hinv (w : V) : φ (ψ w) = w := by
    change x + J (J.symm (w - x)) = w
    rw [J.apply_symm_apply, add_comm, sub_add_cancel]
  have hform : (fun w : V => -J.symm x + J.symm w) = ψ := by
    funext w
    change -J.symm x + J.symm w = J.symm (w - x)
    rw [map_sub, sub_eq_add_neg, add_comm]
  let ν := (volume : Measure V).restrict (ψ ⁻¹' K)
  obtain ⟨c, _, hc⟩ := affine_window_map (-J.symm x) J.symm K hK
  have hmap : Measure.map ψ ν = ENNReal.ofReal c • volume.restrict K := by
    unfold ν
    rw [← hform]
    exact hc
  have hpush : ∀ᵐ z ∂Measure.map ψ ν, H z = X (φ z) := by
    rw [hmap]
    exact Measure.ae_smul_measure he _
  have hp : ∀ᵐ w ∂ν, H (ψ w) = X (φ (ψ w)) :=
    ae_of_ae_map hψ.measurable.aemeasurable hpush
  filter_upwards [hp] with w hw
  change H (ψ w) = X w
  rwa [hinv] at hw

theorem the_physical_scalar_rows_are_smooth_in_one_actual_unscaled_neighborhood :
    ∀ (x : V) (J : V ≃L[ℝ] V),
    let b := EuclideanSpace.basisFun (Fin 4) ℝ
    let E := fun j : Fin 4 => J (b j)
    ∀ U Z : Set V, IsOpen U → x ∈ U →
    (Z = ∅ ∨ (ASDGeometry.normalProjection x = 0 ∧
      Z = {z : V | ASDGeometry.normalProjection z = 0})) →
    ∀ (A : V → G4) (X : V → Fin 4 → ℝ), ContDiffOn ℝ ∞ A U → A x = 1 →
    let μ := (volume : Measure V).restrict U
    (∀ i, MemLp (fun z => X z i) 2 μ) →
    let d := fun (f : V → ℝ) (j : Fin 4) (z : V) => fderiv ℝ f z (E j)
    (∀ f : V → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f → tsupport f ⊆ U \ Z →
      (∀ i j : Fin 4, Integrable (fun z => X z i * d f j z) μ ∧
        (∫ z, X z i * d f j z ∂μ) = ∫ z, X z j * d f i z ∂μ) ∧
      (let g := fun z => ∑ j, ∑ i, A z j i * X z i * d f j z;
       Integrable g μ ∧ (∫ z, g z ∂μ) = 0)) →
    ∃ O : Set V, IsOpen O ∧ x ∈ O ∧ O ⊆ U ∧ ∃ H : V → Fin 4 → ℝ,
      (∀ i, ContDiffOn ℝ ∞ (fun z => H z i) O) ∧
      H =ᵐ[(volume : Measure V).restrict O] X := by
  intro x J b E U Z hU hx hZ A X hA ha μ hX d hw
  let φ := fun z : V => x + J z
  let ψ := fun w : V => J.symm (w - x)
  let D := φ ⁻¹' Z
  have hD : D = ∅ ∨ ∃ (c : V) (L : V ≃L[ℝ] V),
      ASDGeometry.normalProjection c = 0 ∧
      D = {z : V | ASDGeometry.normalProjection (c + L z) = 0} := by
    rcases hZ with hz | ⟨haxis, hz⟩
    · left
      simp [D, hz]
    · right
      refine ⟨x, J, haxis, ?_⟩
      exact congrArg (fun T : Set V => φ ⁻¹' T) hz
  obtain ⟨ho, hzero, hco, hnorm, hmem, hweak⟩ :=
    the_same_affine_chart_transfers_the_scalar_weak_equations_through_the_deleted_set
      x J U Z hU hx A X hA ha hX hw
  obtain ⟨t, ht, _, H, hH, he⟩ :=
    one_local_scalar_density_equation_treats_regular_points_and_the_deleted_axis
      D hD (φ ⁻¹' U) ho hzero (A ∘ φ) hco hnorm (X ∘ φ) hmem hweak
  let K := Metric.ball (0 : V) t
  let O := (ψ ⁻¹' K) ∩ U
  have hK : IsOpen K := Metric.isOpen_ball
  have hψ : ContDiff ℝ ∞ ψ := J.symm.contDiff.comp (contDiff_id.sub contDiff_const)
  have hO : IsOpen O := (hK.preimage hψ.continuous).inter hU
  have hxK : ψ x ∈ K := by
    have hz : ψ x = 0 := by simp [ψ]
    rw [hz]
    exact Metric.mem_ball_self ht
  refine ⟨O, hO, ⟨hxK, hx⟩, inter_subset_right, H ∘ ψ, ?_, ?_⟩
  · intro i
    exact (hH i).comp hψ.contDiffOn (show MapsTo ψ O K from fun _ hz => hz.1)
  · have hp := inverse_affine_agreement x J K hK.measurableSet H X he
    exact hp.filter_mono (ae_mono (Measure.restrict_mono inter_subset_left le_rfl))

private theorem checkedExpected :
  ∀ (x : V) (J : V ≃L[ℝ] V),
    let b := EuclideanSpace.basisFun (Fin 4) ℝ
    let E := fun j : Fin 4 => J (b j)
    ∀ U Z : Set V, IsOpen U → x ∈ U →
    (Z = ∅ ∨ (ASDGeometry.normalProjection x = 0 ∧
      Z = {z : V | ASDGeometry.normalProjection z = 0})) →
    ∀ (A : V → G4) (X : V → Fin 4 → ℝ), ContDiffOn ℝ ∞ A U → A x = 1 →
    let μ := (volume : Measure V).restrict U
    (∀ i, MemLp (fun z => X z i) 2 μ) →
    let d := fun (f : V → ℝ) (j : Fin 4) (z : V) => fderiv ℝ f z (E j)
    (∀ f : V → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f → tsupport f ⊆ U \ Z →
      (∀ i j : Fin 4, Integrable (fun z => X z i * d f j z) μ ∧
        (∫ z, X z i * d f j z ∂μ) = ∫ z, X z j * d f i z ∂μ) ∧
      (let g := fun z => ∑ j, ∑ i, A z j i * X z i * d f j z;
       Integrable g μ ∧ (∫ z, g z ∂μ) = 0)) →
    ∃ O : Set V, IsOpen O ∧ x ∈ O ∧ O ⊆ U ∧ ∃ H : V → Fin 4 → ℝ,
      (∀ i, ContDiffOn ℝ ∞ (fun z => H z i) O) ∧
      H =ᵐ[(volume : Measure V).restrict O] X := the_physical_scalar_rows_are_smooth_in_one_actual_unscaled_neighborhood

end KnotHolonomy.ProofExecution20261113.OriginalThePhysicalScalarRowsAreSmoothInOneActualUnscaledNeighborhood
