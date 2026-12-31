import KnotHolonomy.ProofExecution20261113.OriginalSmoothTransportOfAllSectionsActsOnEveryContinuousSpecialUnitaryReading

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
open OriginalTwoUnitaryReadingsOfOneFiberRecoverTheSameQuotientEndomorphism OriginalSmoothAdjointFramesSupplyTheActualMatrixTransportAndItsDerivative
set_option maxHeartbeats 50000000
open OriginalSmoothTransportOfAllSectionsActsOnEveryContinuousSpecialUnitaryReading
set_option maxHeartbeats 63000000

namespace KnotHolonomy.ProofExecution20261113.OriginalInverseSectionChangeOnAnOrdinaryWindowCarriesTheSamePhysicalAction

universe u v

-- Over the real adjoint model, taking the Hilbert adjoint is a
-- continuous real-linear operation even away from the isometry locus.
private theorem smooth_inverse_frame
    (D : Set E4)
    (τ : E4 → V ≃ₗᵢ[ℝ] V)
    (hτ : ContDiffOn ℝ ∞
      (fun z => (τ z).toContinuousLinearEquiv.toContinuousLinearMap) D) :
    ContDiffOn ℝ ∞
      (fun z => (τ z).symm.toContinuousLinearEquiv.toContinuousLinearMap) D := by
  let adj : (V →L[ℝ] V) →L[ℝ] (V →L[ℝ] V) :=
    { toFun := fun L => star L
      map_add' := by
        intro L K
        exact star_add L K
      map_smul' := by
        intro r L
        change star (r • L) = r • star L
        rw [star_smul, star_trivial]
      cont := by
        change Continuous (ContinuousLinearMap.adjoint :
          (V →L[ℝ] V) → (V →L[ℝ] V))
        exact ContinuousLinearMap.adjoint.continuous }
  let F := fun z => (τ z).toContinuousLinearEquiv.toContinuousLinearMap
  have hs : ContDiffOn ℝ ∞ (adj ∘ F) D :=
    adj.contDiff.comp_contDiffOn hτ
  have inverse :
      (fun z => (τ z).symm.toContinuousLinearEquiv.toContinuousLinearMap) =
        adj ∘ F := by
    funext z
    exact (τ z).star_eq_symm.symm
  rw [inverse]
  exact hs

-- Pullback changes the evaluation point before the frame acts.
private theorem pullback_on_window
    (D X : Set E4) (H : E4 → E4) (Y : E4 → Matrix2)
    (hH : ContDiffOn ℝ ∞ H D)
    (maps : Set.MapsTo H D X)
    (hY : ContDiffOn ℝ 1 Y X)
    (special : ∀ y ∈ X, Y y ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) :
    ContDiffOn ℝ 1 (Y ∘ H) D ∧
      ∀ z ∈ D, (Y ∘ H) z ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  have first : ContDiffOn ℝ 1 H D := hH.of_le (by simp)
  constructor
  · exact hY.comp first maps
  · intro z hz
    have in_X : H z ∈ X := maps hz
    exact special (H z) in_X

private theorem evaluate_transport_on_window
    (D : Set E4)
    (T : E4 → Matrix2 →L[ℝ] Matrix2)
    (P : E4 → Matrix2)
    (hT : ContDiffOn ℝ ∞ T D)
    (hP : ContDiffOn ℝ 1 P D) :
    ContDiffOn ℝ 1 (fun z => T z (P z)) D := by
  have first : ContDiffOn ℝ 1 T D := hT.of_le (by simp)
  exact first.clm_apply hP

-- Surjectivity is required on the original parameters a. Inverting
-- the relation keeps precisely this parameter family as the source.
private theorem inverse_section_relation
    {Γ : Type v}
    (τ : V ≃ₗᵢ[ℝ] V)
    (a b : Γ → V)
    (h : ∀ γ, a γ = τ (b γ)) :
    ∀ γ, b γ = τ.symm (a γ) := by
  intro γ
  calc
    b γ = τ.symm (τ (b γ)) := (τ.symm_apply_apply _).symm
    _ = τ.symm (a γ) := congrArg τ.symm (h γ).symm

theorem the_continuous_pullback_in_the_inverse_adjoint_frame_reads_the_same_action_in_every_ordinary_fiber :
  ∀ (D X : Set E4) (H : E4 → E4) (τ : E4 → V ≃ₗᵢ[ℝ] V)
    (Y : E4 → Matrix2),
    let op : Matrix2 ≃⋆ₐ[ℂ] (SU2Model →L[ℂ] SU2Model) := Matrix.toEuclideanCLM
    let F := fun z => (τ z).toContinuousLinearEquiv.toContinuousLinearMap
    IsOpen D → ContDiffOn ℝ ∞ H D → Set.MapsTo H D X →
    ContDiffOn ℝ ∞ F D → ContDiffOn ℝ 1 Y X →
    (∀ y ∈ X, Y y ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) →
    ∃ M : E4 → Matrix2,
      ContDiffOn ℝ 1 M D ∧ ∀ z ∈ D,
        ∀ {W : Type u} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
          (A B : W ≃ₗᵢ[ℂ] SU2Model) {Γ : Type v} (a b : Γ → V) (Z : Γ → (W →L[ℂ] W)),
          Function.Surjective a → (∀ γ, a γ = τ z (b γ)) →
          (∀ γ x, ASDAdjoint.AdjointFiber.toEnd SU2Model (a γ) (A x) = A (Z γ x)) →
          (∀ γ x, ASDAdjoint.AdjointFiber.toEnd SU2Model (b γ) (B x) = B (Z γ x)) →
          M z ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ ∧
          ∀ f : W ≃L[ℂ] W,
            (∀ x, op (Y (H z)) (A x) = A (f x)) ↔
            (∀ x, op (M z) (B x) = B (f x)) := by
  intro D X H τ Y
  refine fun hD hH maps hτ hY special => ?_
  let σ : E4 → V ≃ₗᵢ[ℝ] V := fun z => (τ z).symm
  have smooth_inverse : ContDiffOn ℝ ∞
      (fun z => (σ z).toContinuousLinearEquiv.toContinuousLinearMap) D :=
    smooth_inverse_frame D τ hτ
  obtain ⟨T, smooth, transport⟩ :=
    one_smooth_matrix_transport_for_all_fibers_agrees_with_every_reading_of_every_actual_special_unitary_action.{u,v}
      D σ hD smooth_inverse
  obtain ⟨regular, unitary⟩ :=
    pullback_on_window D X H Y hH maps hY special
  let M := fun z => T z ((Y ∘ H) z)
  have hM : ContDiffOn ℝ 1 M D :=
    evaluate_transport_on_window D T (Y ∘ H) smooth regular
  refine ⟨M, hM, ?_⟩
  intro z hz W _ _ A B Γ a b Z onto relation ha hb
  have inverse : ∀ γ, b γ = σ z (a γ) :=
    inverse_section_relation (τ z) a b relation
  exact transport z hz A B a b Z onto inverse ha hb (Y (H z)) (unitary z hz)

end KnotHolonomy.ProofExecution20261113.OriginalInverseSectionChangeOnAnOrdinaryWindowCarriesTheSamePhysicalAction
