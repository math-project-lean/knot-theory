import KnotHolonomy.ProofExecution20261113.OriginalOneSmoothMatrixTransportReadsAllTheFramesAndEveryCommutator
import KnotHolonomy.ProofExecution20261113.OriginalTheActualTwoSidedQuaternionConnectionIsMetricInTheOriginalFrames

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open Set Filter MeasureTheory Matrix
open scoped _root_.Topology ContDiff NNReal ENNReal BigOperators Matrix Matrix.Norms.Elementwise Pointwise
open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2 su2)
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
set_option synthInstance.maxSize 8100
set_option maxHeartbeats 380000000

open OriginalOneSmoothMatrixTransportReadsAllTheFramesAndEveryCommutator
open OriginalTheActualTwoSidedQuaternionConnectionIsMetricInTheOriginalFrames

namespace KnotHolonomy.ProofExecution20261113.OriginalTheSameSmoothMatrixTransportPreservesTheQuaternionReading

universe u v

-- Recover the image of an arbitrary quaternion by scaling a unit one.
-- Only the forward preservation of the special unitary group is used.
private theorem recover_scaled_image
    (ρ : Quaternion ℝ →L[ℝ] Matrix2) (ψ : Matrix2 →L[ℝ] Quaternion ℝ)
    (hnorm : ∀ q, ρ q ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ ↔ ‖q‖ = 1)
    (hu : ∀ g : SU2, ρ (ψ g.val) = g.val ∧ ‖ψ g.val‖ = 1)
    (L : Matrix2 →L[ℝ] Matrix2)
    (hs : ∀ g : SU2, L g.val ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) :
    ∀ q, ρ (ψ (L (ρ q))) = L (ρ q) ∧ ‖ψ (L (ρ q))‖ = ‖q‖ := by
  intro q
  by_cases hq : q = 0
  · subst q
    simp
  let w := ‖q‖⁻¹ • q
  have hw : ‖w‖ = 1 := by
    unfold w
    rw [norm_smul, norm_inv, Real.norm_of_nonneg (norm_nonneg q),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hq)]
  have hscale : ‖q‖ • w = q := smul_inv_smul₀ (norm_ne_zero_iff.mpr hq) q
  let g : SU2 := ⟨ρ w, (hnorm w).mpr hw⟩
  let k : SU2 := ⟨L (ρ w), hs g⟩
  have hL : L (ρ q) = ‖q‖ • k.val := by
    calc
      L (ρ q) = L (ρ (‖q‖ • w)) := congrArg (fun x => L (ρ x)) hscale.symm
      _ = ‖q‖ • L (ρ w) := by rw [map_smul, map_smul]
      _ = ‖q‖ • k.val := rfl
  obtain ⟨hback, hunit⟩ := hu k
  rw [hL, map_smul ψ]
  constructor
  · rw [map_smul ρ, hback]
  · rw [norm_smul, hunit, mul_one, Real.norm_of_nonneg (norm_nonneg q)]

theorem the_same_smooth_matrix_transport_preserves_the_quaternion_reading :
  ∀ (D : Set E4) (σ : E4 → V ≃ₗᵢ[ℝ] V),
    let op : Matrix2 ≃⋆ₐ[ℂ] (SU2Model →L[ℂ] SU2Model) := Matrix.toEuclideanCLM
    let F := fun z => (σ z).toContinuousLinearEquiv.toContinuousLinearMap
    IsOpen D → ContDiffOn ℝ ∞ F D →
    ∃ (ρ : Quaternion ℝ →L[ℝ] Matrix2) (ψ : Matrix2 →L[ℝ] Quaternion ℝ),
      (∀ q : Quaternion ℝ,
        ρ q 0 0 = (q.re : ℂ) + (q.imI : ℂ) * Complex.I ∧
        ρ q 0 1 = (q.imJ : ℂ) + (q.imK : ℂ) * Complex.I ∧
        ρ q 1 0 = -star (ρ q 0 1) ∧ ρ q 1 1 = star (ρ q 0 0)) ∧
      (∀ A : Matrix2, ψ A =
        (⟨(A 0 0).re, (A 0 0).im, (A 0 1).re, (A 0 1).im⟩ : Quaternion ℝ)) ∧
      (∀ q, ψ (ρ q) = q) ∧
      (∀ q r, ρ (q * r) = ρ q * ρ r) ∧
      (∀ q, ρ (star q) = star (ρ q)) ∧
      (∀ q, ρ q ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ ↔ ‖q‖ = 1) ∧
      (∀ k : SU2, ρ (ψ k.val) = k.val ∧ ‖ψ k.val‖ = 1) ∧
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
        let A := fun z => ψ.comp ((T z).comp ρ)
        ContDiffOn ℝ ∞ A D ∧
        (∀ z ∈ D, ∀ (u : E4) (q : Quaternion ℝ),
          fderiv ℝ (fun w => A w q) z u = ψ (fderiv ℝ T z u (ρ q))) ∧
        ∀ z ∈ D,
          (∀ g : SU2, T z g.val ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) →
          (∀ M N, T z (M * N) = T z M * T z N) →
          (∀ q, ρ (A z q) = T z (ρ q) ∧ ‖A z q‖ = ‖q‖) ∧
          (∀ q w, A z (q * w) = A z q * A z w) ∧
          (∀ (u : E4) (R : Quaternion ℝ),
            (∀ D', fderiv ℝ T z u D' = T z D' * ρ R - ρ R * T z D') →
            ∀ q, fderiv ℝ (fun w => A w q) z u = A z q * R - R * A z q) := by
  intro D σ op F hD hF
  obtain ⟨T, smooth, read, frames, comm, readings⟩ :=
    one_smooth_matrix_transport_reads_all_the_frames_and_every_commutator.{u,v}
      D σ hD hF
  let _ : LieRing Matrix2 := LieRing.ofAssociativeRing
  obtain ⟨ρ, ψ, hρ, hψ, hleft, hmul, hstar, hn, _, hu, _⟩ :=
    the_actual_two_sided_quaternion_connection_is_metric_in_the_original_frames
      0 0 su2.zero_mem su2.zero_mem
  have hnorm : ∀ q, ρ q ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ ↔ ‖q‖ = 1 :=
    fun q => (hn q).2.2.2
  have hunit : ∀ g : SU2, ρ (ψ g.val) = g.val ∧ ‖ψ g.val‖ = 1 :=
    fun g => ⟨(hu g).1, (hu g).2.1⟩
  let A := fun z => ψ.comp ((T z).comp ρ)
  obtain ⟨hA, hd⟩ := readings ρ ψ
  refine ⟨ρ, ψ, hρ, hψ, hleft, hmul, hstar, hnorm, hunit, T, smooth,
    read, frames, comm, hA, hd, ?_⟩
  intro z hz hs hp
  have image : ∀ q, ρ (A z q) = T z (ρ q) ∧ ‖A z q‖ = ‖q‖ :=
    recover_scaled_image ρ ψ hnorm hunit (T z) hs
  refine ⟨image, ?_, ?_⟩
  · intro q w
    apply (show Function.LeftInverse ψ ρ from hleft).injective
    rw [(image (q * w)).1, hmul, hp, hmul, (image q).1, (image w).1]
  · intro u R hbr q
    calc
      fderiv ℝ (fun w => A w q) z u = ψ (fderiv ℝ T z u (ρ q)) := hd z hz u q
      _ = ψ (T z (ρ q) * ρ R - ρ R * T z (ρ q)) := congrArg ψ (hbr (ρ q))
      _ = ψ (ρ (A z q * R - R * A z q)) := by
        rw [map_sub ρ, hmul, hmul, (image q).1]
      _ = A z q * R - R * A z q := hleft _

private theorem checkedExpected :
  ∀ (D : Set E4) (σ : E4 → V ≃ₗᵢ[ℝ] V),
    let op : Matrix2 ≃⋆ₐ[ℂ] (SU2Model →L[ℂ] SU2Model) := Matrix.toEuclideanCLM
    let F := fun z => (σ z).toContinuousLinearEquiv.toContinuousLinearMap
    IsOpen D → ContDiffOn ℝ ∞ F D →
    ∃ (ρ : Quaternion ℝ →L[ℝ] Matrix2) (ψ : Matrix2 →L[ℝ] Quaternion ℝ),
      (∀ q : Quaternion ℝ,
        ρ q 0 0 = (q.re : ℂ) + (q.imI : ℂ) * Complex.I ∧
        ρ q 0 1 = (q.imJ : ℂ) + (q.imK : ℂ) * Complex.I ∧
        ρ q 1 0 = -star (ρ q 0 1) ∧ ρ q 1 1 = star (ρ q 0 0)) ∧
      (∀ A : Matrix2, ψ A =
        (⟨(A 0 0).re, (A 0 0).im, (A 0 1).re, (A 0 1).im⟩ : Quaternion ℝ)) ∧
      (∀ q, ψ (ρ q) = q) ∧
      (∀ q r, ρ (q * r) = ρ q * ρ r) ∧
      (∀ q, ρ (star q) = star (ρ q)) ∧
      (∀ q, ρ q ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ ↔ ‖q‖ = 1) ∧
      (∀ k : SU2, ρ (ψ k.val) = k.val ∧ ‖ψ k.val‖ = 1) ∧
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
        let A := fun z => ψ.comp ((T z).comp ρ)
        ContDiffOn ℝ ∞ A D ∧
        (∀ z ∈ D, ∀ (u : E4) (q : Quaternion ℝ),
          fderiv ℝ (fun w => A w q) z u = ψ (fderiv ℝ T z u (ρ q))) ∧
        ∀ z ∈ D,
          (∀ g : SU2, T z g.val ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) →
          (∀ M N, T z (M * N) = T z M * T z N) →
          (∀ q, ρ (A z q) = T z (ρ q) ∧ ‖A z q‖ = ‖q‖) ∧
          (∀ q w, A z (q * w) = A z q * A z w) ∧
          (∀ (u : E4) (R : Quaternion ℝ),
            (∀ D', fderiv ℝ T z u D' = T z D' * ρ R - ρ R * T z D') →
            ∀ q, fderiv ℝ (fun w => A w q) z u = A z q * R - R * A z q) := the_same_smooth_matrix_transport_preserves_the_quaternion_reading.{u,v}

end KnotHolonomy.ProofExecution20261113.OriginalTheSameSmoothMatrixTransportPreservesTheQuaternionReading
