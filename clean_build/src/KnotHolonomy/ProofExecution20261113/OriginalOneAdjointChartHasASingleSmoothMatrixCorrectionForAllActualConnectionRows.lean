import KnotHolonomy.ProofExecution20261113.OriginalTheActualTracelessFrameCorrectionIsSmoothWithoutChoosingAUnitaryLift
import KnotHolonomy.ProofExecution20261113.OriginalSmoothAdjointFramesSupplyTheActualMatrixTransportAndItsDerivative
import KnotHolonomy.ProofExecution20261113.OriginalTheTwoActualAdjointReadingsDetermineTheFullDifferentiatedMatrixOperatorAlongTheCurve
import KnotHolonomy.ProofExecution20261113.AdjointModelIdentification

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter MeasureTheory Matrix
open scoped _root_.Topology ContDiff NNReal ENNReal BigOperators Matrix Matrix.Norms.Elementwise Pointwise
open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2)
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofExecution20261113
open OriginalUnitBallDilationPreservesItsActualFormFiberNorms (E4 V)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (matrixRead)
set_option maxRecDepth 25000
set_option maxHeartbeats 22000000
set_option synthInstance.maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open OriginalSmoothAdjointFramesSupplyTheActualMatrixTransportAndItsDerivative
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (bracket the_original_adjoint_rows_read_the_same_unitary_matrix)
private abbrev frameTransportNormedGroup : NormedAddCommGroup (Matrix2 →L[ℝ] Matrix2) :=
  ContinuousLinearMap.toNormedAddCommGroup
attribute [local instance] frameTransportNormedGroup
open KnotHolonomy.Analysis.SU2BoundaryPlane (SU2)
open OriginalTheActualTracelessFrameCorrectionIsSmoothWithoutChoosingAUnitaryLift
open private frame_derivative_on_values conjugation_on_full_space from KnotHolonomy.ProofExecution20261113.OriginalTheTwoActualAdjointReadingsDetermineTheFullDifferentiatedMatrixOperatorAlongTheCurve
set_option maxHeartbeats 156000000
set_option maxRecDepth 52000
set_option synthInstance.maxHeartbeats 1900000

namespace KnotHolonomy.ProofExecution20261113.OriginalOneAdjointChartHasASingleSmoothMatrixCorrectionForAllActualConnectionRows

private theorem readTrace (r : V) : Matrix.trace (matrixRead r) = 0 := by
  have hMem := AdjointModelIdentification.modelMatrix_mem_su2 r
  exact ((KnotHolonomy.Analysis.SU2AngularConnection.mem_su2
    (matrixRead r)).mp hMem).2

theorem the_same_adjoint_observation_transports_all_the_classical_gauge_equations_with_one_smooth_shift :
  ∀ (W : Set E4) (σ : E4 → V ≃ₗᵢ[ℝ] V),
    IsOpen W →
    ContDiffOn ℝ ∞ (fun x => (σ x).toContinuousLinearEquiv.toContinuousLinearMap) W →
    (∀ x ∈ W, ∃ D : Matrix2, D * star D = 1 ∧ star D * D = 1 ∧
      ∀ a : V, matrixRead (σ x a) = D * matrixRead a * star D) →
    ∃ (T : E4 → Matrix2 →L[ℝ] Matrix2) (R : E4 → E4 →L[ℝ] Matrix2),
      ContDiffOn ℝ ∞ T W ∧ ContDiffOn ℝ ∞ R W ∧
      (∀ x (a : V), T x (matrixRead a) = matrixRead (σ x a)) ∧
      ∀ x ∈ W,
        (∀ D : Matrix2, D * star D = 1 →
          (∀ a : V, matrixRead (σ x a) = D * matrixRead a * star D) →
          ∀ M, T x M = D * M * star D) ∧
        (∀ M ∈ SU2, T x M ∈ SU2) ∧
        ∀ (v : E4) (r₀ r₁ : V),
        (∀ a : V, ∃ A B : E4 → V, A x = a ∧
          DifferentiableAt ℝ A x ∧ DifferentiableAt ℝ B x ∧
          (∀ᶠ y in 𝓝 x, B y = σ y (A y)) ∧
          fderiv ℝ B x v + bracket r₁ (B x) =
            σ x (fderiv ℝ A x v + bracket r₀ (A x))) →
        R x v = matrixRead (r₁ - σ x r₀) ∧
        ∀ (u : E4 → Matrix2) (a b : Matrix2), DifferentiableAt ℝ u x →
          fderiv ℝ u x v = u x * a - b * u x →
          let g := fun z => T z (u z)
          DifferentiableAt ℝ g x ∧
          fderiv ℝ g x v = g x * (T x a + R x v) - (T x b + R x v) * g x := by
  intro W σ hW hσ hPoint
  let F := fun x => (σ x).toContinuousLinearEquiv.toContinuousLinearMap
  obtain ⟨hSpan, T, hT, hValues, hPack, hDerivative⟩ :=
    a_smooth_adjoint_frame_extends_to_all_complex_matrices_with_the_same_differentiated_commutator
      W σ hW hσ

  -- Every implementing matrix agrees on the whole space with this same T.
  have hFull (x : E4) (D : Matrix2) (hRight : D * star D = 1)
      (hRead : ∀ a : V, matrixRead (σ x a) = D * matrixRead a * star D) :
      ∀ M, T x M = D * M * star D :=
    conjugation_on_full_space (σ x) (T x) D hRight hRead hSpan (hPack x)
  have hFrame : ∀ x ∈ W, ∃ D : Matrix2,
      D * star D = 1 ∧ star D * D = 1 ∧
      ∀ M, T x M = D * M * star D := by
    intro x hx
    obtain ⟨D, hRight, hLeft, hRead⟩ := hPoint x hx
    exact ⟨D, hRight, hLeft, hFull x D hRight hRead⟩

  -- Construct R before introducing points, directions or connection rows.
  obtain ⟨R, hR, hAt⟩ :=
    the_same_conjugation_on_the_full_matrix_space_recovers_the_true_traceless_shift_in_every_direction
      W T hW hT hFrame
  refine ⟨T, R, hT, hR, hValues, ?_⟩
  intro x hx
  obtain ⟨_, hGroup, hGauge⟩ := hAt x hx
  refine ⟨hFull x, hGroup, ?_⟩
  intro v r₀ r₁ hSections
  let r := r₁ - σ x r₀
  have hF : DifferentiableAt ℝ F x :=
    (hσ.contDiffAt (hW.mem_nhds hx)).differentiableAt (by simp)
  have hRows : ∀ a : V, (fderiv ℝ F x v) a = bracket (σ x a) r := by
    obtain ⟨D, _, hLeft, hRead⟩ := hPoint x hx
    exact frame_derivative_on_values σ x v r₀ r₁ D hLeft hRead hSections hF
  have hAll : ∀ M : Matrix2, fderiv ℝ T x v M =
      T x M * matrixRead r - matrixRead r * T x M :=
    hDerivative x hx v r hRows
  exact hGauge v (matrixRead r) (readTrace r) hAll

end KnotHolonomy.ProofExecution20261113.OriginalOneAdjointChartHasASingleSmoothMatrixCorrectionForAllActualConnectionRows
