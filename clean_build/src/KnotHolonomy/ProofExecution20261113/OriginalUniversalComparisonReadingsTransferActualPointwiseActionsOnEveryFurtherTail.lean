import KnotHolonomy.ProofExecution20261113.OriginalEitherOrientedComparisonMakesTheActualGaugeRatioCauchyInTheOppositeFrame
import KnotHolonomy.ProofExecution20261113.OriginalTwoUnitaryReadingsOfOneFiberRecoverTheSameQuotientEndomorphism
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
open OriginalTwoUnitaryReadingsOfOneFiberRecoverTheSameQuotientEndomorphism OriginalEitherOrientedComparisonMakesTheActualGaugeRatioCauchyInTheOppositeFrame
set_option maxHeartbeats 77500000
set_option maxRecDepth 42000
def KnotHolonomy.ProofExecution20261113.OriginalUniversalComparisonReadingsTransferActualPointwiseActionsOnEveryFurtherTail.SameLateRelativeReadings.{v}
    {Γ : Type v} (a b : Γ → V) (U Y : ℕ → SU2) : Prop :=
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N,
      ∃ g : SU2, ‖(U m : Matrix2) * (g : Matrix2) * star (U n : Matrix2) - 1‖ < ε ∧
        ∀ (σ : V ≃ₗᵢ[ℝ] V) (T₂ : Matrix2 →L[ℝ] Matrix2) (Φ : SU2 → SU2),
          (∀ γ, a γ = σ (b γ)) →
          (∀ v, T₂ (matrixRead v) = matrixRead (σ v)) →
          (∀ u : SU2, T₂ (u : Matrix2) = (Φ u : Matrix2)) →
          (∀ M N, T₂ (M * N) = T₂ M * T₂ N) →
          (g : Matrix2) = T₂ (star (Y m : Matrix2) * (Y n : Matrix2))

namespace KnotHolonomy.ProofExecution20261113.OriginalUniversalComparisonReadingsTransferActualPointwiseActionsOnEveryFurtherTail

universe u v

-- In the reverse orientation the last factor must be the same D.
-- We keep the two actions together so there is no second choice of frame.
private theorem mutually_inverse_frame_actions
    {W : Type u} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    (A B : W ≃ₗᵢ[ℂ] SU2Model) :
    let op : Matrix2 ≃⋆ₐ[ℂ] (SU2Model →L[ℂ] SU2Model) := Matrix.toEuclideanCLM
    let D := op.symm (B.symm.trans A).toContinuousLinearEquiv.toContinuousLinearMap
    (∀ w, op D (B w) = A w) ∧
      (∀ w, op (star D) (A w) = B w) := by
  intro op D
  let F := B.symm.trans A
  obtain ⟨_, _, hf, hb, _⟩ :=
    each_unitary_identification_transports_the_actual_adjoint_matrix_and_all_special_unitary_values F
  have forward (w : W) : F (B w) = A w := by
    change A (B.symm (B w)) = A w
    rw [B.symm_apply_apply]
  have backward (w : W) : F.symm (A w) = B w := by
    rw [← forward w, F.symm_apply_apply]
  constructor
  · intro w
    calc
      op D (B w) = F (B w) := hf (B w)
      _ = A w := forward w
  · intro w
    calc
      op (star D) (A w) = F.symm (A w) := hb (A w)
      _ = B w := backward w

-- The operator on the source frame need not preserve the special unitary
-- group. Surjectivity of the target chart tests equality on the whole fiber.
private theorem identify_conjugate_by_action
    {W : Type u} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    (A B : W ≃ₗᵢ[ℂ] SU2Model)
    (op : Matrix2 ≃⋆ₐ[ℂ] (SU2Model →L[ℂ] SU2Model))
    (P E : Matrix2)
    (hf : ∀ w, op P (B w) = A w)
    (hb : ∀ w, op E (A w) = B w)
    (M G : Matrix2)
    (hG : ∀ w, op G (A w) = A (B.symm (op M (B w)))) :
    G = P * M * E := by
  have hread (y : SU2Model) : op P y = A (B.symm y) := by
    calc
      op P y = op P (B (B.symm y)) := by rw [B.apply_symm_apply]
      _ = A (B.symm y) := hf (B.symm y)
  have product :
      op (P * M * E) = (op P * op M) * op E := by
    calc
      op (P * M * E) = op (P * M) * op E := map_mul op _ _
      _ = (op P * op M) * op E := by rw [map_mul]
  have hproduct (w : W) :
      op (P * M * E) (A w) = A (B.symm (op M (B w))) := by
    calc
      op (P * M * E) (A w) =
          ((op P * op M) * op E) (A w) := by rw [product]
      _ = op P (op M (op E (A w))) := rfl
      _ = op P (op M (B w)) := by rw [hb w]
      _ = A (B.symm (op M (B w))) := hread _
  apply op.injective
  apply ContinuousLinearMap.ext
  intro y
  obtain ⟨w, rfl⟩ := A.surjective y
  exact (hG w).trans (hproduct w).symm

-- The universal quantifier in SameLateRelativeReadings is used for
-- the particular g furnished by the error estimate, with m and n fixed.
private theorem universal_readings_give_conjugated_estimates
    {W : Type u} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    (A B : W ≃ₗᵢ[ℂ] SU2Model) {Γ : Type v}
    (a b : Γ → V) (Z : Γ → (W →L[ℂ] W))
    (ha : ∀ γ x, ASDAdjoint.AdjointFiber.toEnd SU2Model (a γ) (A x) = A (Z γ x))
    (hb : ∀ γ x, ASDAdjoint.AdjointFiber.toEnd SU2Model (b γ) (B x) = B (Z γ x))
    (U Y : ℕ → SU2) (h : SameLateRelativeReadings a b U Y)
    (P E : Matrix2) :
    let op : Matrix2 ≃⋆ₐ[ℂ] (SU2Model →L[ℂ] SU2Model) := Matrix.toEuclideanCLM
    (∀ w, op P (B w) = A w) →
    (∀ w, op E (A w) = B w) →
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N,
      ‖(U m : Matrix2) *
        (P * (star (Y m : Matrix2) * (Y n : Matrix2)) * E) *
          star (U n : Matrix2) - 1‖ < ε := by
  intro op hP hE
  obtain ⟨σ, T, Φ, _, _, _, _, _, _, recover⟩ :=
    every_universal_reading_in_a_second_unitary_frame_recovers_the_same_fiber_endomorphism_and_determinant
      A B a b Z ha hb
  intro ε hε
  obtain ⟨N, hN⟩ := h ε hε
  refine ⟨N, ?_⟩
  intro m hm n hn
  obtain ⟨g, hsmall, htest⟩ := hN m hm n hn
  let M := star (Y m : Matrix2) * (Y n : Matrix2)
  have hphysical :
      ∀ w, op (g : Matrix2) (A w) = A (B.symm (op M (B w))) :=
    (recover M g htest).2
  have heq : (g : Matrix2) = P * M * E :=
    identify_conjugate_by_action A B op P E hP hE M (g : Matrix2) hphysical
  change ‖(U m : Matrix2) * (P * M * E) * star (U n : Matrix2) - 1‖ < ε
  rw [← heq]
  exact hsmall

private theorem restrict_comparisons_to_subsequence
    (U Y : ℕ → SU2) (P E : Matrix2)
    (h : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N,
      ‖(U m : Matrix2) *
        (P * (star (Y m : Matrix2) * (Y n : Matrix2)) * E) *
          star (U n : Matrix2) - 1‖ < ε)
    (s : ℕ → ℕ) (hs : StrictMono s) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N,
      ‖(U (s m) : Matrix2) *
        (P * (star (Y (s m) : Matrix2) * (Y (s n) : Matrix2)) * E) *
          star (U (s n) : Matrix2) - 1‖ < ε := by
  intro ε hε
  obtain ⟨N, hN⟩ := h ε hε
  refine ⟨N, ?_⟩
  intro m hm n hn
  have hm' : N ≤ s m := le_trans hm (hs.id_le m)
  have hn' : N ≤ s n := le_trans hn (hs.id_le n)
  exact hN (s m) hm' (s n) hn'

theorem one_of_the_two_universal_late_readings_transports_the_gauge_ratio_along_any_further_subsequence :
  ∀ {W : Type u} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    (A B : W ≃ₗᵢ[ℂ] SU2Model) {Γ : Type v}
    (a b : Γ → V) (Z : Γ → (W →L[ℂ] W)),
    let op : Matrix2 ≃⋆ₐ[ℂ] (SU2Model →L[ℂ] SU2Model) := Matrix.toEuclideanCLM
    (∀ γ x, ASDAdjoint.AdjointFiber.toEnd SU2Model (a γ) (A x) = A (Z γ x)) →
    (∀ γ x, ASDAdjoint.AdjointFiber.toEnd SU2Model (b γ) (B x) = B (Z γ x)) →
    ∀ U Y : ℕ → SU2,
      SameLateRelativeReadings a b U Y ∨ SameLateRelativeReadings b a Y U →
      ∀ s : ℕ → ℕ, StrictMono s →
        ∀ (d : ℕ) (Q : ℕ → Matrix2) (g : ℕ → W ≃L[ℂ] W),
          (∀ n w, op (Q n) (B w) = B (g n w)) →
          CauchySeq (fun n => (Y (s (d + n)) : Matrix2) * star (Q n)) →
          ∃ M : ℕ → Matrix2, (∀ n w, op (M n) (A w) = A (g n w)) ∧
            CauchySeq (fun n => (U (s (d + n)) : Matrix2) * star (M n)) := by
  intro W instW instInner A B Γ a b Z op ha hb U Y h s hs d Q g hQ htail
  let D := op.symm (B.symm.trans A).toContinuousLinearEquiv.toContinuousLinearMap
  have hframes :
      (∀ w, op D (B w) = A w) ∧ (∀ w, op (star D) (A w) = B w) :=
    mutually_inverse_frame_actions A B
  let Us : ℕ → SU2 := fun n => U (s n)
  let Ys : ℕ → SU2 := fun n => Y (s n)
  let L := fun n => (Us n : Matrix2)
  let R := fun n => (Ys n : Matrix2)
  have hcomparison :
      (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N,
        ‖L m * (D * (star (R m) * R n) * star D) * star (L n) - 1‖ < ε) ∨
      (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N,
        ‖R m * (star D * (star (L m) * L n) * D) * star (R n) - 1‖ < ε) := by
    rcases h with hforward | hreverse
    · left
      have hfull :=
        universal_readings_give_conjugated_estimates A B a b Z ha hb U Y
          hforward D (star D) hframes.1 hframes.2
      exact restrict_comparisons_to_subsequence U Y D (star D) hfull s hs
    · right
      have hfull :=
        universal_readings_give_conjugated_estimates B A b a Z hb ha Y U
          hreverse (star D) D hframes.2 hframes.1
      exact restrict_comparisons_to_subsequence Y U (star D) D hfull s hs
  -- The shift acts on the index of the subsequence, so the old sample
  -- in the Cauchy hypothesis is precisely Ys (d + n).
  have hinput : CauchySeq (fun n => R (d + n) * star (Q n)) := htail
  exact either_oriented_overlap_bound_transfers_the_tail_gauge_ratio_to_the_actual_fixed_reading
    A B Us Ys hcomparison d Q g hQ hinput

end KnotHolonomy.ProofExecution20261113.OriginalUniversalComparisonReadingsTransferActualPointwiseActionsOnEveryFurtherTail
