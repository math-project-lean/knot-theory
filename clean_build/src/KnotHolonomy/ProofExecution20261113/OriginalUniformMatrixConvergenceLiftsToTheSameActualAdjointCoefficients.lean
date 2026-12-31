import KnotHolonomy.ProofExecution20261113.OriginalClassicalPhysicalProductsReadTheirActualAdjointValuesInEveryDirection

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
open OriginalSU2WeakGaugeRowsHaveTheirActualMatrixAlgebra (the_actual_su2_matrix_algebra_has_its_real_continuous_maps)
set_option maxHeartbeats 68000000
open OriginalSU2WeakGaugeRowsHaveTheirActualMatrixAlgebra (firstDet actualSpecialUnitaryVelocity the_same_special_unitary_transformed_matrix_has_its_actual_adjoint_value)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (transformedValue)
set_option maxHeartbeats 74000000
open OriginalClassicalPhysicalProductsReadTheirActualAdjointValuesInEveryDirection
set_option maxHeartbeats 81000000

namespace KnotHolonomy.ProofExecution20261113.OriginalUniformMatrixConvergenceLiftsToTheSameActualAdjointCoefficients

private theorem recover_coefficient_on_domain
    (X : Set E4) (F : E4 → Matrix2) (B : E4 → V)
    (read : V →L[ℝ] Matrix2) (project : Matrix2 →L[ℝ] V)
    (hread : ∀ a, read a = matrixRead a)
    (hid : project.comp read = ContinuousLinearMap.id ℝ V)
    (hB : ∀ z ∈ X, matrixRead (B z) = F z) :
    Set.EqOn (project ∘ F) B X := by
  intro z hz
  have hF : read (B z) = F z :=
    (hread (B z)).trans (hB z hz)
  calc
    (project ∘ F) z = project (F z) := rfl
    _ = project (read (B z)) := congrArg project hF.symm
    _ = (project.comp read) (B z) := rfl
    _ = (ContinuousLinearMap.id ℝ V) (B z) := by rw [hid]
    _ = B z := rfl

private theorem uniform_convergence_after_projection
    (X : Set E4) (F : ℕ → E4 → Matrix2) (G : E4 → Matrix2)
    (B : ℕ → E4 → V) (project : Matrix2 →L[ℝ] V)
    (hF : TendstoUniformlyOn F G atTop X)
    (hB : ∀ n, Set.EqOn (project ∘ F n) (B n) X) :
    TendstoUniformlyOn B (project ∘ G) atTop X := by
  have hproj : UniformContinuous (fun M => project M) :=
    project.uniformContinuous
  have hlim :
      TendstoUniformlyOn (fun n => project ∘ F n)
        (project ∘ G) atTop X :=
    hproj.comp_tendstoUniformlyOn hF
  have heventually :
      ∀ᶠ n in atTop, Set.EqOn (project ∘ F n) (B n) X :=
    Filter.Eventually.of_forall hB
  exact hlim.congr heventually

private theorem read_limit_on_domain
    (X : Set E4) (F : ℕ → E4 → Matrix2) (G : E4 → Matrix2)
    (B : ℕ → E4 → V) (C : E4 → V)
    (read : V →L[ℝ] Matrix2)
    (hread : ∀ a, read a = matrixRead a)
    (hB : ∀ n z, z ∈ X → matrixRead (B n z) = F n z)
    (hF : TendstoUniformlyOn F G atTop X)
    (hC : TendstoUniformlyOn B C atTop X) :
    ∀ z ∈ X, matrixRead (C z) = G z := by
  intro z hz
  have hcoeff :
      Tendsto (fun n => B n z) atTop (𝓝 (C z)) :=
    hC.tendsto_at hz
  have hmatrix :
      Tendsto (fun n => F n z) atTop (𝓝 (G z)) :=
    hF.tendsto_at hz
  have hreadAt : ContinuousAt (fun a => read a) (C z) :=
    read.continuous.continuousAt
  have hreadLimit :
      Tendsto (fun n => read (B n z)) atTop (𝓝 (read (C z))) :=
    hreadAt.tendsto.comp hcoeff
  have hseq : (fun n => read (B n z)) = (fun n => F n z) := by
    funext n
    exact (hread (B n z)).trans (hB n z hz)
  rw [hseq] at hreadLimit
  calc
    matrixRead (C z) = read (C z) := (hread (C z)).symm
    _ = G z := tendsto_nhds_unique hreadLimit hmatrix

theorem the_transformed_connection_rows_and_their_uniform_limit_take_values_in_the_original_adjoint_space :
  ∀ (X : Set E4) (A : ℕ → Fin 4 → E4 → V) (P : ℕ → E4 → Matrix2)
    (G : Fin 4 → E4 → Matrix2),
    let e := S4StereographicMetric.basis
    let row := fun (U : E4 → Matrix2) (F : Fin 4 → E4 → V) (j : Fin 4) (z : E4) =>
      (U z * matrixRead (F j z) - fderiv ℝ U z (e j)) * star (U z)
    IsOpen X → (∀ n j, ContinuousOn (A n j) X) →
    (∀ n, ContDiffOn ℝ 1 (P n) X ∧ ∀ z ∈ X, P n z ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) →
    (∀ j, ContinuousOn (G j) X ∧
      TendstoUniformlyOn (fun n => row (P n) (A n) j) (G j) atTop X) →
    ∃ (B : ℕ → Fin 4 → E4 → V) (C : Fin 4 → E4 → V),
      (∀ n j, ContinuousOn (B n j) X ∧
        ∀ z ∈ X, matrixRead (B n j z) = row (P n) (A n) j z ∧
          fderiv ℝ (P n) z (e j) + matrixRead (B n j z) * P n z = P n z * matrixRead (A n j z)) ∧
      ∀ j, ContinuousOn (C j) X ∧ (∀ z ∈ X, matrixRead (C j z) = G j z) ∧
        TendstoUniformlyOn (fun n => B n j) (C j) atTop X := by
  intro X A P G e row hX hA hP hG
  have hsamples :
      ∀ n : ℕ, ∃ B : Fin 4 → E4 → V,
        (∀ j, ContinuousOn (B j) X) ∧
        ∀ j z, z ∈ X →
          matrixRead (B j z) = row (P n) (A n) j z ∧
          fderiv ℝ (P n) z (e j) + matrixRead (B j z) * P n z =
            P n z * matrixRead (A n j z) := by
    intro n
    exact every_classical_special_unitary_comparison_has_the_original_adjoint_transform_and_the_literal_directional_equation
      X (A n) (P n) hX (hA n) (hP n).1 (hP n).2
  choose B hB using hsamples
  obtain ⟨read, project, hread, _, hid, _⟩ :=
    the_actual_adjoint_matrix_read_has_its_skew_trace_projection
  let C : Fin 4 → E4 → V := fun j => project ∘ G j
  refine ⟨B, C, ?_, ?_⟩
  · intro n j
    exact ⟨(hB n).1 j, (hB n).2 j⟩
  intro j
  let F : ℕ → E4 → Matrix2 := fun n => row (P n) (A n) j
  let b : ℕ → E4 → V := fun n => B n j
  have hs : ∀ n z, z ∈ X → matrixRead (b n z) = F n z := by
    intro n z hz
    exact ((hB n).2 j z hz).1
  have heq : ∀ n, Set.EqOn (project ∘ F n) (b n) X := by
    intro n
    exact recover_coefficient_on_domain X (F n) (b n)
      read project hread hid (hs n)
  have hF : TendstoUniformlyOn F (G j) atTop X :=
    (hG j).2
  have hlim : TendstoUniformlyOn b (C j) atTop X :=
    uniform_convergence_after_projection X F (G j) b project hF heq
  have hcont : ContinuousOn (C j) X :=
    project.continuous.comp_continuousOn (hG j).1
  have hvalue : ∀ z ∈ X, matrixRead (C j z) = G j z :=
    read_limit_on_domain X F (G j) b (C j) read hread hs hF hlim
  exact ⟨hcont, hvalue, hlim⟩

end KnotHolonomy.ProofExecution20261113.OriginalUniformMatrixConvergenceLiftsToTheSameActualAdjointCoefficients
