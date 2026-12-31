import KnotHolonomy.ProofExecution20261113.OriginalSmallWeakGaugeDefectsAreTheSamePointwiseClassicalErrors

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter MeasureTheory Matrix
open scoped _root_.Topology ContDiff NNReal ENNReal BigOperators Matrix Matrix.Norms.Elementwise Pointwise
open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2)
open KnotHolonomy.Analysis.SU2BoundaryPlane (SU2)
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofExecution20261113
open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4 Ball V)
open OriginalCoulombOverlapHasItsActualRelativeGauge
open OriginalSmoothDilationGaugeHasItsActualUniformMatrixJets (direction)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (matrixRead)
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 900000
set_option maxHeartbeats 15000000
open OriginalUnitBallSecondWeakJetsHaveTheirActualSymmetry (μ)
open OriginalH1GaugeHasItsActualWeakSecondJet (GaugeSecondJet weakMatrixSecond)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 20000000
open scoped BoundedContinuousFunction
open OriginalRelativeCoulombOverlapKeepsItsActualLimit
open OriginalCoulombOverlapWindowsShareTheirActualSubsequence
open OriginalGoodBallCoulombHasItsSameHolderFields (WholeWeakRow)
set_option maxHeartbeats 34000000
set_option maxRecDepth 18000
set_option maxHeartbeats 56000000
open OriginalSU2WeakGaugeRowsHaveTheirActualMatrixAlgebra (the_actual_adjoint_matrix_read_has_its_skew_trace_projection)
set_option maxHeartbeats 47000000
open OriginalSmallWeakGaugeDefectsAreTheSamePointwiseClassicalErrors
open OriginalSU2WeakGaugeRowsHaveTheirActualMatrixAlgebra (the_actual_su2_matrix_algebra_has_its_real_continuous_maps)
set_option maxHeartbeats 54000000

namespace KnotHolonomy.ProofExecution20261113.OriginalAnchorQuotientsHaveTheirActualPointwiseSmallClassicalGaugeDefect

private theorem comparison_in_the_special_unitary_group
    {O : Set E4} (u₀ w₀ : E4 → SU2) {H : E4 → Matrix2}
    (hH : ∀ z ∈ O, H z ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) :
    ∀ z ∈ O, star (u₀ z : Matrix2) * H z * (w₀ z : Matrix2) ∈
      Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  intro z hz
  have hinv : star (u₀ z : Matrix2) ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ :=
    ((u₀ z)⁻¹ : SU2).property
  have hleft : star (u₀ z : Matrix2) * H z ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ :=
    (Matrix.specialUnitaryGroup (Fin 2) ℂ).mul_mem hinv (hH z hz)
  exact (Matrix.specialUnitaryGroup (Fin 2) ℂ).mul_mem hleft (w₀ z).property

private theorem comparison_in_the_same_ae_class
    {O : Set E4} {U W u₀ w₀ : E4 → SU2} (H : E4 → Matrix2)
    (hu : u₀ =ᵐ[volume.restrict O] U)
    (hw : w₀ =ᵐ[volume.restrict O] W) :
    (fun z => star (u₀ z : Matrix2) * H z * (w₀ z : Matrix2)) =ᵐ[volume.restrict O]
      (fun z => star (U z : Matrix2) * H z * (W z : Matrix2)) := by
  filter_upwards [hu, hw] with z hleft hright
  rw [hleft, hright]

private theorem comparison_is_classical
    {O : Set E4} {u₀ w₀ : E4 → SU2} {H : E4 → Matrix2}
    (hu : ContDiffOn ℝ 1 (fun z => (u₀ z : Matrix2)) O)
    (hw : ContDiffOn ℝ 1 (fun z => (w₀ z : Matrix2)) O)
    (hH : ContDiffOn ℝ 1 H O) :
    ContDiffOn ℝ 1 (fun z => star (u₀ z : Matrix2) * H z * (w₀ z : Matrix2)) O := by
  obtain ⟨mulR, starR, _, hmul, hstar, _, _⟩ :=
    the_actual_su2_matrix_algebra_has_its_real_continuous_maps
  have hprod {P Q : E4 → Matrix2}
      (hP : ContDiffOn ℝ 1 P O)
      (hQ : ContDiffOn ℝ 1 Q O) :
      ContDiffOn ℝ 1 (fun z => P z * Q z) O := by
    have hmap : ContDiffOn ℝ 1 (fun z => mulR (P z)) O :=
      mulR.contDiff.comp_contDiffOn hP
    have hpair : ContDiffOn ℝ 1 (fun z => mulR (P z) (Q z)) O :=
      hmap.clm_apply hQ
    simpa only [hmul] using hpair
  have hstarR : ContDiffOn ℝ 1 (fun z => starR (u₀ z : Matrix2)) O :=
    starR.contDiff.comp_contDiffOn hu
  have hinv : ContDiffOn ℝ 1 (fun z => star (u₀ z : Matrix2)) O := by
    simpa only [hstar] using hstarR
  have hleft : ContDiffOn ℝ 1 (fun z => star (u₀ z : Matrix2) * H z) O :=
    hprod hinv hH
  exact hprod hleft hw

theorem the_inverse_middle_forward_product_in_the_same_continuous_frames_is_classical_and_has_small_error_everywhere :
  ∀ (O : Set E4) (U W u₀ w₀ : E4 → SU2) (H : E4 → Matrix2)
    (A B a b : Fin 4 → E4 → V) (D : Fin 4 → E4 → Matrix2) (ε : ℝ),
    let η := (volume : Measure E4).restrict O
    let e := S4StereographicMetric.basis
    let Y := fun z => star (U z : Matrix2) * H z * (W z : Matrix2)
    let F := fun z => star (u₀ z : Matrix2) * H z * (w₀ z : Matrix2)
    IsOpen O → O ⊆ Ball → 0 < ε →
    (u₀ =ᵐ[η] U) → (w₀ =ᵐ[η] W) →
    ContDiffOn ℝ 1 (fun z => (u₀ z : Matrix2)) O →
    ContDiffOn ℝ 1 (fun z => (w₀ z : Matrix2)) O →
    ContDiffOn ℝ 1 H O → (∀ z ∈ O, H z ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) →
    (∀ j, ContinuousOn (a j) O ∧ ContinuousOn (b j) O) →
    (∀ᵐ z ∂η, ∀ j, a j z = A j z ∧ b j z = B j z) →
    (∀ j, MemLp (D j) 2 η ∧ overlapWeakDerivative O Y (D j) j) →
    (∀ᵐ z ∂η, ∀ j, ‖D j z + matrixRead (A j z) * Y z -
      Y z * matrixRead (B j z)‖ < ε / 2) →
    ContDiffOn ℝ 1 F O ∧ (F =ᵐ[η] Y) ∧
    (∀ᵐ z ∂η, ∀ j, fderiv ℝ F z (e j) = D j z) ∧
    ∀ z ∈ O, F z ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ ∧
      ∀ j, ‖fderiv ℝ F z (e j) + matrixRead (a j z) * F z -
        F z * matrixRead (b j z)‖ < ε := by
  intro O U W u₀ w₀ H A B a b D ε η e Y F hO hOB hε hu hw hcu hcw hcH hH hc hab hD hsmall
  have hF : ContDiffOn ℝ 1 F O :=
    comparison_is_classical (u₀ := u₀) (w₀ := w₀) hcu hcw hcH
  have heq : F =ᵐ[η] Y :=
    comparison_in_the_same_ae_class H hu hw
  have hmem : ∀ z ∈ O, F z ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ :=
    comparison_in_the_special_unitary_group u₀ w₀ hH
  have hhalf : ε / 2 < ε := half_lt_self hε
  obtain ⟨hrows, hclosed⟩ :=
    the_actual_c1_representative_keeps_the_weak_directional_rows_and_the_defect_bound_at_every_point
      O Y F D A B a b (ε / 2) hO hOB hD hF heq hc hab hsmall
  refine ⟨hF, heq, hrows, ?_⟩
  intro z hz
  refine ⟨hmem z hz, ?_⟩
  intro j
  have hle : ‖fderiv ℝ F z (e j) + matrixRead (a j z) * F z -
      F z * matrixRead (b j z)‖ ≤ ε / 2 :=
    hclosed z hz j
  exact hle.trans_lt hhalf

end KnotHolonomy.ProofExecution20261113.OriginalAnchorQuotientsHaveTheirActualPointwiseSmallClassicalGaugeDefect
