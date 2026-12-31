import KnotHolonomy.ProofExecution20261113.OriginalSmoothTransportOfAllSectionsActsOnEveryContinuousSpecialUnitaryReading
import Mathlib.Analysis.Quaternion
import KnotHolonomy.ProofExecution20261113.OriginalSmoothAdjointFramesSupplyTheActualMatrixTransportAndItsDerivative
import KnotHolonomy.ProofExecution20261113.OriginalTwoUnitaryReadingsOfOneFiberRecoverTheSameQuotientEndomorphism

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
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
set_option backward.isDefEq.respectTransparency false
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (bracket the_original_adjoint_rows_read_the_same_unitary_matrix)
open ASDSectors (SU2Model)
private abbrev actualMatrixOperatorGroup : NormedAddCommGroup (Matrix2 →L[ℝ] Matrix2) :=
  ContinuousLinearMap.toNormedAddCommGroup
attribute [local instance] actualMatrixOperatorGroup
open OriginalTwoUnitaryReadingsOfOneFiberRecoverTheSameQuotientEndomorphism OriginalSmoothAdjointFramesSupplyTheActualMatrixTransportAndItsDerivative
set_option maxHeartbeats 120000000

namespace KnotHolonomy.ProofExecution20261113.OriginalOneSmoothMatrixTransportReadsAllTheFramesAndEveryCommutator

universe u v

open private recover_adjoint_values scalar_laws_from_vector_action identify_matrix_operators from
  KnotHolonomy.ProofExecution20261113.OriginalSmoothTransportOfAllSectionsActsOnEveryContinuousSpecialUnitaryReading
open private assemble differentiate_assemble from
  KnotHolonomy.ProofExecution20261113.OriginalSmoothAdjointFramesSupplyTheActualMatrixTransportAndItsDerivative

-- The scalar component commutes with any R. The two other components
-- need the commutator identity only on adjoint vectors.
private theorem extend_commutator
    (T : E4 → Matrix2 →L[ℝ] Matrix2) (F : E4 → V →L[ℝ] V)
    (decompose : ∀ M : Matrix2, ∃ (c : ℂ) (a b : V), M = assemble c a b)
    (packed : ∀ z c a b, T z (assemble c a b) = assemble c (F z a) (F z b))
    (z u : E4) (R : Matrix2)
    (hT : DifferentiableAt ℝ T z) (hF : DifferentiableAt ℝ F z)
    (hbr : ∀ a, matrixRead (fderiv ℝ F z u a) =
      matrixRead (F z a) * R - R * matrixRead (F z a)) :
    ∀ M, fderiv ℝ T z u M = T z M * R - R * T z M := by
  intro M
  obtain ⟨c, a, b, rfl⟩ := decompose M
  rw [differentiate_assemble T F z u hT hF c a b (fun y => packed y c a b),
    packed, hbr, hbr]
  simp only [assemble, add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul,
    one_mul, mul_one, smul_sub]
  abel

-- Precomposition and postcomposition are fixed. In particular, no
-- multiplicative or inverse laws for the two linear readings enter here.
private theorem fixed_readings
    (D : Set E4) (hD : IsOpen D)
    (T : E4 → Matrix2 →L[ℝ] Matrix2) (hT : ContDiffOn ℝ ∞ T D)
    (ρ : Quaternion ℝ →L[ℝ] Matrix2) (ψ : Matrix2 →L[ℝ] Quaternion ℝ) :
        let A := fun z => ψ.comp ((T z).comp ρ)
        ContDiffOn ℝ ∞ A D ∧
        (∀ z ∈ D, ∀ (u : E4) (q : Quaternion ℝ),
          fderiv ℝ (fun w => A w q) z u = ψ (fderiv ℝ T z u (ρ q))) := by
  intro A
  have pre : ContDiffOn ℝ ∞ (fun _ : E4 => ρ) D := contDiffOn_const
  have post : ContDiffOn ℝ ∞ (fun _ : E4 => ψ) D := contDiffOn_const
  refine ⟨post.clm_comp (hT.clm_comp pre), ?_⟩
  intro z hz u q
  have hTz : DifferentiableAt ℝ T z :=
    (hT.differentiableOn (by simp) z hz).differentiableAt (hD.mem_nhds hz)
  let ev := ContinuousLinearMap.apply ℝ Matrix2 (ρ q)
  let L := ψ.comp ev
  have hd : HasFDerivAt (fun w => A w q) (L.comp (fderiv ℝ T z)) z :=
    L.hasFDerivAt.comp z hTz.hasFDerivAt
  rw [hd.fderiv]
  rfl

theorem one_smooth_matrix_transport_reads_all_the_frames_and_every_commutator :
  ∀ (D : Set E4) (σ : E4 → V ≃ₗᵢ[ℝ] V),
    let op : Matrix2 ≃⋆ₐ[ℂ] (SU2Model →L[ℂ] SU2Model) := Matrix.toEuclideanCLM
    let F := fun z => (σ z).toContinuousLinearEquiv.toContinuousLinearMap
    IsOpen D → ContDiffOn ℝ ∞ F D →
    ∃ T : E4 → Matrix2 →L[ℝ] Matrix2,
      ContDiffOn ℝ ∞ T D ∧
      (∀ z a, T z (matrixRead a) = matrixRead (σ z a)) ∧
      (∀ z ∈ D,
        ∀ {W : Type u} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
          (A B : W ≃ₗᵢ[ℂ] SU2Model) {Γ : Type v} (a b : Γ → V) (Z : Γ → (W →L[ℂ] W)),
          Function.Surjective a → (∀ γ, b γ = σ z (a γ)) →
          (∀ γ x, ASDAdjoint.AdjointFiber.toEnd SU2Model (a γ) (A x) = A (Z γ x)) →
          (∀ γ x, ASDAdjoint.AdjointFiber.toEnd SU2Model (b γ) (B x) = B (Z γ x)) →
          T z 1 = 1 ∧
          (∀ M N, T z (M * N) = T z M * T z N) ∧
          (∀ g : SU2, T z g.val ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) ∧
          (∀ M x, op (T z M) (B x) = B (A.symm (op M (A x))))) ∧
      (∀ z ∈ D, ∀ (u : E4) (R : Matrix2),
        (∀ a, matrixRead (fderiv ℝ F z u a) =
          matrixRead (σ z a) * R - R * matrixRead (σ z a)) →
        ∀ M, fderiv ℝ T z u M = T z M * R - R * T z M) ∧
      ∀ (ρ : Quaternion ℝ →L[ℝ] Matrix2) (ψ : Matrix2 →L[ℝ] Quaternion ℝ),
        let A := fun z => ψ.comp ((T z).comp ρ)
        ContDiffOn ℝ ∞ A D ∧
        (∀ z ∈ D, ∀ (u : E4) (q : Quaternion ℝ),
          fderiv ℝ (fun w => A w q) z u = ψ (fderiv ℝ T z u (ρ q))) := by
  intro D σ op F hD hF
  obtain ⟨decompose, T, smooth, readT, packed, _⟩ :=
    a_smooth_adjoint_frame_extends_to_all_complex_matrices_with_the_same_differentiated_commutator
      D σ hD hF
  refine ⟨T, smooth, readT, ?_, ?_, fixed_readings D hD T smooth⟩
  · intro z _ W _ _ A B Γ a b Z onto given ha hb
    obtain ⟨ρ, L, Φ, observed, read, special, product, _, action, _⟩ :=
      every_universal_reading_in_a_second_unitary_frame_recovers_the_same_fiber_endomorphism_and_determinant
        B A b a Z hb ha
    have adjoint := recover_adjoint_values a b (σ z) ρ L onto given observed read
    obtain ⟨unit, scalar⟩ := scalar_laws_from_vector_action A B op L action
    have same := identify_matrix_operators (T z) L (σ z) decompose (packed z)
      unit scalar adjoint
    rw [same]
    refine ⟨unit, product, ?_, action⟩
    intro g
    rw [special g]
    exact (Φ g).property
  · intro z hz u R hbr
    have hTz : DifferentiableAt ℝ T z :=
      (smooth.differentiableOn (by simp) z hz).differentiableAt (hD.mem_nhds hz)
    have hFz : DifferentiableAt ℝ F z :=
      (hF.differentiableOn (by simp) z hz).differentiableAt (hD.mem_nhds hz)
    exact extend_commutator T F decompose packed z u R hTz hFz hbr

private theorem checkedExpected :
  ∀ (D : Set E4) (σ : E4 → V ≃ₗᵢ[ℝ] V),
    let op : Matrix2 ≃⋆ₐ[ℂ] (SU2Model →L[ℂ] SU2Model) := Matrix.toEuclideanCLM
    let F := fun z => (σ z).toContinuousLinearEquiv.toContinuousLinearMap
    IsOpen D → ContDiffOn ℝ ∞ F D →
    ∃ T : E4 → Matrix2 →L[ℝ] Matrix2,
      ContDiffOn ℝ ∞ T D ∧
      (∀ z a, T z (matrixRead a) = matrixRead (σ z a)) ∧
      (∀ z ∈ D,
        ∀ {W : Type u} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
          (A B : W ≃ₗᵢ[ℂ] SU2Model) {Γ : Type v} (a b : Γ → V) (Z : Γ → (W →L[ℂ] W)),
          Function.Surjective a → (∀ γ, b γ = σ z (a γ)) →
          (∀ γ x, ASDAdjoint.AdjointFiber.toEnd SU2Model (a γ) (A x) = A (Z γ x)) →
          (∀ γ x, ASDAdjoint.AdjointFiber.toEnd SU2Model (b γ) (B x) = B (Z γ x)) →
          T z 1 = 1 ∧
          (∀ M N, T z (M * N) = T z M * T z N) ∧
          (∀ g : SU2, T z g.val ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) ∧
          (∀ M x, op (T z M) (B x) = B (A.symm (op M (A x))))) ∧
      (∀ z ∈ D, ∀ (u : E4) (R : Matrix2),
        (∀ a, matrixRead (fderiv ℝ F z u a) =
          matrixRead (σ z a) * R - R * matrixRead (σ z a)) →
        ∀ M, fderiv ℝ T z u M = T z M * R - R * T z M) ∧
      ∀ (ρ : Quaternion ℝ →L[ℝ] Matrix2) (ψ : Matrix2 →L[ℝ] Quaternion ℝ),
        let A := fun z => ψ.comp ((T z).comp ρ)
        ContDiffOn ℝ ∞ A D ∧
        (∀ z ∈ D, ∀ (u : E4) (q : Quaternion ℝ),
          fderiv ℝ (fun w => A w q) z u = ψ (fderiv ℝ T z u (ρ q))) := one_smooth_matrix_transport_reads_all_the_frames_and_every_commutator.{u,v}

end KnotHolonomy.ProofExecution20261113.OriginalOneSmoothMatrixTransportReadsAllTheFramesAndEveryCommutator
