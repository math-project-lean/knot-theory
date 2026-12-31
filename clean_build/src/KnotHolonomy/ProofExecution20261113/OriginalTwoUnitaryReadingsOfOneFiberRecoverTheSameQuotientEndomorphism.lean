import KnotHolonomy.ProofExecution20261113.OriginalUnitaryChangesOfChartFrameSupplyTheActualMatrixTransport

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
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 24000000
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (bracket the_original_adjoint_rows_read_the_same_unitary_matrix)
open ASDSectors (SU2Model)
private abbrev actualMatrixOperatorGroup : NormedAddCommGroup (Matrix2 →L[ℝ] Matrix2) :=
  ContinuousLinearMap.toNormedAddCommGroup
attribute [local instance] actualMatrixOperatorGroup
open OriginalUnitaryChangesOfChartFrameSupplyTheActualMatrixTransport
set_option maxHeartbeats 36000000

namespace KnotHolonomy.ProofExecution20261113.OriginalTwoUnitaryReadingsOfOneFiberRecoverTheSameQuotientEndomorphism

universe u v

theorem every_universal_reading_in_a_second_unitary_frame_recovers_the_same_fiber_endomorphism_and_determinant :
  ∀ {W : Type u} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    (A B : W ≃ₗᵢ[ℂ] SU2Model) {Γ : Type v}
    (a b : Γ → V) (Z : Γ → (W →L[ℂ] W)),
    let op : Matrix2 ≃⋆ₐ[ℂ] (SU2Model →L[ℂ] SU2Model) := Matrix.toEuclideanCLM
    (∀ γ x, ASDAdjoint.AdjointFiber.toEnd SU2Model (a γ) (A x) = A (Z γ x)) →
    (∀ γ x, ASDAdjoint.AdjointFiber.toEnd SU2Model (b γ) (B x) = B (Z γ x)) →
    ∃ (σ : V ≃ₗᵢ[ℝ] V) (T₂ : Matrix2 →L[ℝ] Matrix2) (Φ : SU2 → SU2),
      (∀ γ, a γ = σ (b γ)) ∧
      (∀ v, T₂ (matrixRead v) = matrixRead (σ v)) ∧
      (∀ u : SU2, T₂ (u : Matrix2) = (Φ u : Matrix2)) ∧
      (∀ M N, T₂ (M * N) = T₂ M * T₂ N) ∧
      (∀ M, (T₂ M).det = M.det) ∧
      (∀ M x, op (T₂ M) (A x) = A (B.symm (op M (B x)))) ∧
      (∀ (M : Matrix2) (g : SU2),
        (∀ (ρ : V ≃ₗᵢ[ℝ] V) (L : Matrix2 →L[ℝ] Matrix2) (F : SU2 → SU2),
          (∀ γ, a γ = ρ (b γ)) →
          (∀ v, L (matrixRead v) = matrixRead (ρ v)) →
          (∀ u : SU2, L (u : Matrix2) = (F u : Matrix2)) →
          (∀ X Y, L (X * Y) = L X * L Y) →
          (g : Matrix2) = L M) →
        (g : Matrix2) = T₂ M ∧ ∀ x, op (g : Matrix2) (A x) = A (B.symm (op M (B x)))) := by
  intro W _ _ A B Γ a b Z
  let op : Matrix2 ≃⋆ₐ[ℂ] (SU2Model →L[ℂ] SU2Model) := Matrix.toEuclideanCLM
  refine fun ha hb => ?_
  let D : SU2Model ≃ₗᵢ[ℂ] SU2Model := B.symm.trans A
  have frame (x : W) : D (B x) = A x := by
    change A (B.symm (B x)) = A x
    rw [B.symm_apply_apply]
  obtain ⟨_, _, _, _, σ, T₂, Φ, adjoint, _, vector, determinant, reading,
      special, product⟩ :=
    each_unitary_identification_transports_the_actual_adjoint_matrix_and_all_special_unitary_values D
  have same_action (γ : Γ) (x : W) :
      ASDAdjoint.AdjointFiber.toEnd SU2Model (a γ) (A x) =
        ASDAdjoint.AdjointFiber.toEnd SU2Model (σ (b γ)) (A x) := by
    calc
      ASDAdjoint.AdjointFiber.toEnd SU2Model (a γ) (A x) = A (Z γ x) := ha γ x
      _ = D (B (Z γ x)) := (frame _).symm
      _ = D (ASDAdjoint.AdjointFiber.toEnd SU2Model (b γ) (B x)) :=
        congrArg D (hb γ x).symm
      _ = ASDAdjoint.AdjointFiber.toEnd SU2Model (σ (b γ)) (D (B x)) :=
        (adjoint (b γ) (B x)).symm
      _ = ASDAdjoint.AdjointFiber.toEnd SU2Model (σ (b γ)) (A x) := by
        rw [frame]
  have same (γ : Γ) : a γ = σ (b γ) := by
    apply Subtype.ext
    apply ContinuousLinearMap.ext
    intro y
    obtain ⟨x, rfl⟩ := A.surjective y
    exact same_action γ x
  have action (M : Matrix2) (x : W) :
      op (T₂ M) (A x) = A (B.symm (op M (B x))) := by
    calc
      op (T₂ M) (A x) = op (T₂ M) (D (B x)) := congrArg (op (T₂ M)) (frame x).symm
      _ = D (op M (B x)) := vector M (B x)
      _ = A (B.symm (op M (B x))) := rfl
  refine ⟨σ, T₂, Φ, same, reading, special, product, determinant, action, ?_⟩
  intro M g universal
  have value : (g : Matrix2) = T₂ M :=
    universal σ T₂ Φ same reading special product
  refine ⟨value, ?_⟩
  intro x
  rw [value]
  exact action M x

end KnotHolonomy.ProofExecution20261113.OriginalTwoUnitaryReadingsOfOneFiberRecoverTheSameQuotientEndomorphism
