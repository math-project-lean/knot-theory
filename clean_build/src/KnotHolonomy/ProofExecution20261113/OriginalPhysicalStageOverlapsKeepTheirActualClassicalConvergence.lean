import KnotHolonomy.ProofExecution20261113.OriginalAffineCoulombChartsHaveTheirCommonPullbackOverlap
import KnotHolonomy.ProofExecution20261113.OriginalWeakPolarComparisonCarriesItsActualSobolevJets
import KnotHolonomy.ProofExecution20261113.OriginalExhaustedStageTransitionsKeepTheirActualPhysicalFirstJets

noncomputable section
open Set Filter MeasureTheory Matrix
open scoped _root_.Topology ContDiff ENNReal BigOperators Matrix Matrix.Norms.Elementwise
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option maxHeartbeats 18000000

namespace KnotHolonomy.ProofExecution20261113.OriginalPhysicalStageOverlapsKeepTheirActualClassicalConvergence

open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2)
open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4 Ball)
open OriginalRelativeCoulombOverlapKeepsItsActualLimit (MatrixOverlapJet)
open OriginalWeakPolarComparisonCarriesItsActualSobolevJets (derivativeRow)

def ExpectedActualPositiveStageChartKeepsItsSameInverseAndNullSets : Prop :=
  ∀ (φ : E4 ≃ₜ E4) (c : E4) (r : ℝ), 0 < r →
    (∀ x, φ x = c + r • x) →
    (∀ y, φ.symm y = r⁻¹ • (y - c)) ∧
    Measure.QuasiMeasurePreserving φ volume volume ∧
    Measure.QuasiMeasurePreserving φ.symm volume volume

def ExpectedActualPhysicalOverlapWeakJetKeepsItsOwnClassicalDerivative : Prop :=
  ∀ (U : Set E4) (φ : E4 ≃ₜ E4) (c : E4) (r : ℝ)
    (H : E4 → Matrix2) (D : Fin 4 → E4 → Matrix2) (Q : Fin 4 → Fin 4 → E4 → Matrix2),
    IsOpen U → φ ⁻¹' U ⊆ Ball → 0 < r → (∀ x, φ x = c + r • x) →
    ContinuousOn H U → (∀ k, ContinuousOn (D k) U) → MatrixOverlapJet U H D Q →
    ContDiffOn ℝ 1 H U ∧ ∀ k x, x ∈ U → derivativeRow H k x = D k x

def ExpectedActualStageAndLimitOverlapKeepTheirSameUniformClassicalRows : Prop :=
  ∀ (U : Set E4) (φ : E4 ≃ₜ E4) (c : E4) (r : ℝ)
    (H : ℕ → E4 → Matrix2) (D : ℕ → Fin 4 → E4 → Matrix2)
    (Q : ℕ → Fin 4 → Fin 4 → E4 → Matrix2)
    (g : ℕ → E4 → Matrix2) (p : ℕ → Fin 4 → E4 → Matrix2)
    (G : E4 → Matrix2) (P : Fin 4 → E4 → Matrix2) (J : Fin 4 → Fin 4 → E4 → Matrix2),
    let W := φ ⁻¹' U
    let μU : Measure E4 := volume.restrict U
    IsOpen U → W ⊆ Ball → 0 < r → (∀ x, φ x = c + r • x) →
    (∀ n, MatrixOverlapJet W (H n) (D n) (Q n)) →
    (∀ n, ContinuousOn (g n) U ∧ ∀ k, ContinuousOn (p n k) U) →
    (∀ n, g n =ᵐ[μU] (H n ∘ φ.symm) ∧ ∀ k, p n k =ᵐ[μU] (D n k ∘ φ.symm)) →
    ContinuousOn G U → (∀ k, ContinuousOn (P k) U) →
    MatrixOverlapJet U G (fun k x => r⁻¹ • P k x) J →
    (∀ K, IsCompact K → K ⊆ U →
      TendstoUniformlyOn g G atTop K ∧ ∀ k, TendstoUniformlyOn (fun n => p n k) (P k) atTop K) →
    (∀ n, MatrixOverlapJet W (g n ∘ φ) (fun k => p n k ∘ φ) (Q n)) ∧
    (∀ n, ContDiffOn ℝ 1 (g n) U) ∧ ContDiffOn ℝ 1 G U ∧
    (∀ k x, x ∈ U → derivativeRow G k x = r⁻¹ • P k x ∧
      ∀ n, derivativeRow (g n) k x = r⁻¹ • p n k x) ∧
    ∀ K, IsCompact K → K ⊆ U →
      TendstoUniformlyOn g G atTop K ∧ ∀ k,
        TendstoUniformlyOn (fun n => derivativeRow (g n) k)
          (derivativeRow G k) atTop K


open OriginalAffineCoulombChartsHaveTheirCommonPullbackOverlap
  (the_actual_affine_overlap_measure_has_its_fourth_power_factor
    the_actual_affine_overlap_pulls_its_ordered_second_matrix_rows)
open OriginalExhaustedStageTransitionsKeepTheirActualPhysicalFirstJets
  (the_actual_stage_overlap_continuous_reads_are_its_exact_physical_first_jets)

private theorem positive_affine_quasiMeasurePreserving (φ : E4 ≃ₜ E4) (c : E4) (r : ℝ)
    (hr : 0 < r) (hφ : ∀ x, φ x = c + r • x) :
    Measure.QuasiMeasurePreserving φ volume volume := by
  let T := fun x : E4 => c + r • x
  have hAffine : (φ : E4 → E4) = T := funext hφ
  have hImage : T '' (univ : Set E4) = univ := by
    rw [← hAffine]
    exact Set.eq_univ_of_forall fun y => ⟨φ.symm y, mem_univ _, φ.apply_symm_apply y⟩
  have hMapRestrict : Measure.map T ((volume : Measure E4).restrict univ) =
      ENNReal.ofReal ((r ^ 4)⁻¹) • volume.restrict (T '' univ) :=
    (the_actual_affine_overlap_measure_has_its_fourth_power_factor
      c r univ hr MeasurableSet.univ).2.2.1
  have hMap : Measure.map T (volume : Measure E4) = ENNReal.ofReal ((r ^ 4)⁻¹) • volume := by
    simpa only [hImage, Measure.restrict_univ] using hMapRestrict
  refine ⟨φ.continuous.measurable, ?_⟩
  rw [hAffine, hMap]
  exact Measure.smul_absolutelyContinuous

theorem the_actual_positive_stage_chart_keeps_its_same_inverse_and_null_sets :
    ExpectedActualPositiveStageChartKeepsItsSameInverseAndNullSets := by
  intro φ c r hr hφ
  have hInv (y : E4) : φ.symm y = r⁻¹ • (y - c) := by
    have hAt : y = c + r • φ.symm y := (φ.apply_symm_apply y).symm.trans (hφ (φ.symm y))
    have hSub : y - c = r • φ.symm y := by
      simpa only [add_sub_cancel_left] using congrArg (fun v : E4 => v - c) hAt
    rw [hSub, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
  refine ⟨hInv, positive_affine_quasiMeasurePreserving φ c r hr hφ, ?_⟩
  apply positive_affine_quasiMeasurePreserving φ.symm (-(r⁻¹ • c)) r⁻¹ (inv_pos.mpr hr)
  intro y
  rw [hInv y, smul_sub, sub_eq_add_neg, add_comm]

theorem the_actual_physical_overlap_weak_jet_keeps_its_own_classical_derivative :
    ExpectedActualPhysicalOverlapWeakJetKeepsItsOwnClassicalDerivative := by
  intro U φ c r H D Q hU hBall hr hφ hH hD hJet
  let W := φ ⁻¹' U
  let T := fun x : E4 => c + r • x
  let P : Fin 4 → E4 → Matrix2 := fun k x => r • D k x
  let Q' : Fin 4 → Fin 4 → E4 → Matrix2 := fun j k x => r ^ 2 • Q j k (T x)
  have hAffine : (φ : E4 → E4) = T := funext hφ
  have hImage : T '' W = U := by
    rw [← hAffine]
    exact φ.surjective.image_preimage U
  have hOnImage : MatrixOverlapJet (T '' W) H D Q := hImage.symm ▸ hJet
  have hPull : MatrixOverlapJet W (H ∘ φ) (fun k => P k ∘ φ) Q' := by
    rw [hAffine]
    exact the_actual_affine_overlap_pulls_its_ordered_second_matrix_rows
      c r W H D Q hr (hU.preimage φ.continuous) hOnImage.1 hOnImage.2.1 hOnImage.2.2
  obtain ⟨hInv, hForward, _⟩ :=
    the_actual_positive_stage_chart_keeps_its_same_inverse_and_null_sets φ c r hr hφ
  have hValueEq : H =ᵐ[(volume : Measure E4).restrict U] ((H ∘ φ) ∘ φ.symm) :=
    Eventually.of_forall fun x => (congrArg H (φ.apply_symm_apply x)).symm
  have hRowEq (k : Fin 4) :
      P k =ᵐ[(volume : Measure E4).restrict U] ((P k ∘ φ) ∘ φ.symm) :=
    Eventually.of_forall fun x => (congrArg (P k) (φ.apply_symm_apply x)).symm
  have hP (k : Fin 4) : ContinuousOn (P k) U := (hD k).const_smul r
  obtain ⟨_, _, hDiff, hRows⟩ :=
    the_actual_stage_overlap_continuous_reads_are_its_exact_physical_first_jets
      U φ c r (H ∘ φ) H (fun k => P k ∘ φ) P Q' hU hBall hr hInv hForward
      hPull hH hP hValueEq hRowEq
  refine ⟨hDiff, fun k x hx => ?_⟩
  simpa only [P, smul_smul, inv_mul_cancel₀ hr.ne', one_smul] using hRows k x hx

theorem the_actual_stage_and_limit_overlap_keep_their_same_uniform_classical_rows :
    ExpectedActualStageAndLimitOverlapKeepTheirSameUniformClassicalRows := by
  intro U φ c r H D Q g p G P J W μU hU hBall hr hφ hJet hCont hAE hG hP hLimitJet hUniform
  obtain ⟨hInv, hForward, _⟩ :=
    the_actual_positive_stage_chart_keeps_its_same_inverse_and_null_sets φ c r hr hφ
  have hStage (n : ℕ) :=
    the_actual_stage_overlap_continuous_reads_are_its_exact_physical_first_jets
      U φ c r (H n) (g n) (D n) (p n) (Q n) hU hBall hr hInv hForward
      (hJet n) (hCont n).1 (hCont n).2 (hAE n).1 (hAE n).2
  obtain ⟨hLimitDiff, hLimitRows⟩ :=
    the_actual_physical_overlap_weak_jet_keeps_its_own_classical_derivative
      U φ c r G (fun k x => r⁻¹ • P k x) J hU hBall hr hφ hG
      (fun k => (hP k).const_smul r⁻¹) hLimitJet
  refine ⟨fun n => (hStage n).1, fun n => (hStage n).2.2.1, hLimitDiff,
    fun k x hx => ⟨hLimitRows k x hx, fun n => (hStage n).2.2.2 k x hx⟩, ?_⟩
  intro K hK hKU
  obtain ⟨hUniformValue, hUniformRows⟩ := hUniform K hK hKU
  refine ⟨hUniformValue, fun k => ?_⟩
  have hScaled :
      TendstoUniformlyOn (fun n x => r⁻¹ • p n k x) (fun x => r⁻¹ • P k x) atTop K :=
    (r⁻¹ • ContinuousLinearMap.id ℝ Matrix2).uniformContinuous.comp_tendstoUniformlyOn
      (hUniformRows k)
  exact (hScaled.congr (Eventually.of_forall fun n x hx =>
    ((hStage n).2.2.2 k x (hKU hx)).symm)).congr_right
      (fun x hx => (hLimitRows k x (hKU hx)).symm)

end KnotHolonomy.ProofExecution20261113.OriginalPhysicalStageOverlapsKeepTheirActualClassicalConvergence
