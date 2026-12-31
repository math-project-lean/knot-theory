import KnotHolonomy.ProofExecution20261113.OriginalOneQuaternionIsometryCarriesTheSameFourReferenceRows
import KnotHolonomy.ProofExecution20261113.AdjointModelIdentification

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 900000
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 380000000

open Set Filter Matrix
open scoped _root_.Topology ContDiff BigOperators Matrix Matrix.Norms.Elementwise
open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2 su2)
open KnotHolonomy.Analysis.SU2BoundaryPlane (SU2)
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofExecution20261113
open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4 V)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (matrixRead)
open ASDSectors (SU2Model)
private abbrev actualMatrixOperatorGroup : NormedAddCommGroup (Matrix2 →L[ℝ] Matrix2) :=
  ContinuousLinearMap.toNormedAddCommGroup
attribute [local instance] actualMatrixOperatorGroup
open OriginalOneQuaternionIsometryCarriesTheSameFourReferenceRows
open TheOrderedQuaternionEntriesRecoverTheOriginalSpecialUnitaryGroupAndItsLieAlgebra

namespace KnotHolonomy.ProofExecution20261113.OriginalTheSameQuaternionFrameDifferentiatesTheTwoActualConnectionRows

universe u

private def readLinear : V →ₗ[ℝ] Matrix2 where
  toFun := ASDAdjoint.modelMatrix
  map_add' x y := by
    ext i j
    simp [ASDAdjoint.modelMatrix, ASDAdjoint.AdjointFiber.toEnd]
  map_smul' s x := by
    ext i j
    simp [ASDAdjoint.modelMatrix, ASDAdjoint.AdjointFiber.toEnd]

private theorem read_weighted
    (c : Fin 4 → ℝ) (Y : Fin 4 → V) :
    matrixRead (∑ k, c k • Y k) = ∑ k, c k • matrixRead (Y k) := by
  change readLinear (∑ k, c k • Y k) = ∑ k, c k • readLinear (Y k)
  rw [map_sum]
  exact Finset.sum_congr rfl fun k _ => map_smul readLinear (c k) (Y k)

-- The transported input acts on the left, whereas the requested
-- derivative uses a right commutator with the connection difference.
private theorem column_difference
    (ρ : Quaternion ℝ →L[ℝ] Matrix2)
    (T : Matrix2 →L[ℝ] Matrix2)
    (P : Quaternion ℝ ≃ₗᵢ[ℝ] Quaternion ℝ)
    (mul : ∀ M N, T (M * N) = T M * T N)
    (compat : ∀ x, ρ (P x) = T (ρ x))
    (c : Fin 4 → ℝ) (E : Fin 4 → Quaternion ℝ)
    (B : Quaternion ℝ) (U Y : Matrix2) (hU : T U = Y) :
    T (∑ k, c k • (ρ (E k) * U - U * ρ (E k))) - (ρ B * Y - Y * ρ B) =
      Y * ρ (B - (∑ k, c k • P (E k))) -
        ρ (B - (∑ k, c k • P (E k))) * Y := by
  let S := ∑ k, c k • P (E k)
  have hsum :
      T (∑ k, c k • (ρ (E k) * U - U * ρ (E k))) =
        ρ S * Y - Y * ρ S := by
    unfold S
    rw [map_sum, map_sum, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl ?_
    intro k _
    rw [map_smul, map_sub, mul, mul, hU, map_smul, compat,
      smul_sub, smul_mul_assoc, mul_smul_comm]
  rw [hsum, map_sub, mul_sub, sub_mul]
  unfold S
  abel

private theorem shifted_column
    (ψ : Matrix2 →L[ℝ] Quaternion ℝ)
    (P : Quaternion ℝ ≃ₗᵢ[ℝ] Quaternion ℝ)
    (σ : V ≃ₗᵢ[ℝ] V)
    (compat : ∀ a, P (ψ (matrixRead a)) = ψ (matrixRead (σ a)))
    (c : Fin 4 → ℝ) (E : Fin 4 → Quaternion ℝ) (X : Fin 4 → V)
    (B : Quaternion ℝ) :
    (B - (∑ k, c k • P (E k))) +
      (∑ k, c k • P (E k + ψ (matrixRead (X k)))) =
        B + ψ (matrixRead (∑ k, c k • σ (X k))) := by
  have hsum :
      (∑ k, c k • P (E k + ψ (matrixRead (X k)))) =
        (∑ k, c k • P (E k)) + ψ (matrixRead (∑ k, c k • σ (X k))) := by
    rw [read_weighted c (fun k => σ (X k)), map_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl ?_
    intro k _
    rw [map_add, compat, smul_add, map_smul]
  rw [hsum, ← add_assoc, sub_add_cancel]

theorem the_same_quaternion_frame_differentiates_the_two_actual_connection_rows :
  ∀ (D : Set E4) (σ : E4 → V ≃ₗᵢ[ℝ] V),
    let op : Matrix2 ≃⋆ₐ[ℂ] (SU2Model →L[ℂ] SU2Model) := Matrix.toEuclideanCLM
    let F := fun z => (σ z).toContinuousLinearEquiv.toContinuousLinearMap
    IsOpen D → ContDiffOn ℝ ∞ F D →
    ∀ (ρ₀ : Quaternion ℝ →L[ℝ] Matrix2) (ψ₀ : Matrix2 →L[ℝ] Quaternion ℝ),
      (∀ q : Quaternion ℝ,
        ρ₀ q 0 0 = (q.re : ℂ) + (q.imI : ℂ) * Complex.I ∧
        ρ₀ q 0 1 = (q.imJ : ℂ) + (q.imK : ℂ) * Complex.I ∧
        ρ₀ q 1 0 = -star (ρ₀ q 0 1) ∧ ρ₀ q 1 1 = star (ρ₀ q 0 0)) →
      (∀ A : Matrix2, ψ₀ A =
        (⟨(A 0 0).re, (A 0 0).im, (A 0 1).re, (A 0 1).im⟩ : Quaternion ℝ)) →
    ∀ (W : E4 → Type u) [∀ z, NormedAddCommGroup (W z)]
        [∀ z, InnerProductSpace ℂ (W z)] (Γ : Type u),
      (∀ z ∈ D, ∃ A B : W z ≃ₗᵢ[ℂ] SU2Model,
        ∃ (a b : Γ → V) (Z : Γ → (W z →L[ℂ] W z)),
          Function.Surjective a ∧ (∀ γ, b γ = σ z (a γ)) ∧
          (∀ γ x, ASDAdjoint.AdjointFiber.toEnd SU2Model (a γ) (A x) = A (Z γ x)) ∧
          (∀ γ x, ASDAdjoint.AdjointFiber.toEnd SU2Model (b γ) (B x) = B (Z γ x))) →
    ∃ (T : E4 → Matrix2 →L[ℝ] Matrix2)
      (frame : E4 → Quaternion ℝ ≃ₗᵢ[ℝ] Quaternion ℝ),
      ContDiffOn ℝ ∞ T D ∧
      (∀ z a, T z (matrixRead a) = matrixRead (σ z a)) ∧
      ContDiffOn ℝ ∞ (fun z => (frame z).toContinuousLinearEquiv.toContinuousLinearMap) D ∧
      (∀ q, ContDiffOn ℝ ∞ (fun z => frame z q) D) ∧
      (∀ z ∈ D,
        ∀ {Y : Type u} [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]
          (A B : Y ≃ₗᵢ[ℂ] SU2Model) {Λ : Type u} (a b : Λ → V) (Z : Λ → (Y →L[ℂ] Y)),
          Function.Surjective a → (∀ γ, b γ = σ z (a γ)) →
          (∀ γ x, ASDAdjoint.AdjointFiber.toEnd SU2Model (a γ) (A x) = A (Z γ x)) →
          (∀ γ x, ASDAdjoint.AdjointFiber.toEnd SU2Model (b γ) (B x) = B (Z γ x)) →
          ∀ M x, op (T z M) (B x) = B (A.symm (op M (A x)))) ∧
      ∀ z ∈ D, T z 1 = 1 ∧
        (∀ M N, T z (M * N) = T z M * T z N) ∧
        (∀ q, ρ₀ (frame z q) = T z (ρ₀ q)) ∧
        (∀ q w, frame z (q * w) = frame z q * frame z w) ∧
        ∀ (M : Matrix (Fin 4) (Fin 4) ℝ)
          (B E : Fin 4 → Quaternion ℝ) (X : Fin 4 → V),
          let e := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ)
          let C₀ := fun i => B i - (∑ k, M k i • frame z (E k))
          (∀ i a, matrixRead (fderiv ℝ F z (e i) a) =
            T z (∑ k, M k i • (ρ₀ (E k) * matrixRead a - matrixRead a * ρ₀ (E k))) -
            (ρ₀ (B i) * matrixRead (σ z a) - matrixRead (σ z a) * ρ₀ (B i))) →
          (∀ i x, fderiv ℝ (fun w => frame w x) z (e i) =
            frame z x * C₀ i - C₀ i * frame z x) ∧
          (∀ i, C₀ i + (∑ k, M k i • frame z (E k)) = B i) ∧
          (∀ i, C₀ i + (∑ k, M k i • frame z (E k + ψ₀ (matrixRead (X k)))) =
            B i + ψ₀ (matrixRead (∑ k, M k i • σ z (X k)))) := by
  intro D σ op F hD hF ρ₀ ψ₀ hρ₀ hψ₀ W _ _ Γ hw
  obtain ⟨T, frame, smooth, read, reg, eval, action, laws⟩ :=
    one_quaternion_isometry_carries_the_same_four_reference_rows.{u}
      D σ hD hF ρ₀ ψ₀ hρ₀ hψ₀ W Γ hw
  let _ : LieRing Matrix2 := LieRing.ofAssociativeRing
  obtain ⟨_, left, _, _, _, _, _, lie, _⟩ :=
    the_ordered_quaternion_entries_are_faithful_multiplicative_and_recover_both_original_matrix_carriers
      ρ₀ ψ₀ hρ₀ hψ₀
  have recover (a : V) : ρ₀ (ψ₀ (matrixRead a)) = matrixRead a :=
    (lie (matrixRead a) (AdjointModelIdentification.modelMatrix_mem_su2 a)).1
  refine ⟨T, frame, smooth, read, reg, eval, action, ?_⟩
  intro z hz
  obtain ⟨hone, hmul, himage, hprod, hcomm⟩ := laws z hz
  have hshift (a : V) :
      frame z (ψ₀ (matrixRead a)) = ψ₀ (matrixRead (σ z a)) := by
    calc
      frame z (ψ₀ (matrixRead a)) =
          ψ₀ (ρ₀ (frame z (ψ₀ (matrixRead a)))) := (left _).symm
      _ = ψ₀ (matrixRead (σ z a)) := by rw [himage, recover, read]
  refine ⟨hone, hmul, himage, hprod, ?_⟩
  intro M B E X e C₀ hrow
  refine ⟨?_, ?_, ?_⟩
  · intro i
    apply hcomm (e i) (C₀ i)
    intro a
    exact (hrow i a).trans
      (column_difference ρ₀ (T z) (frame z) hmul himage (fun k => M k i)
        E (B i) (matrixRead a) (matrixRead (σ z a)) (read z a))
  · intro i
    exact sub_add_cancel _ _
  · intro i
    exact shifted_column ψ₀ (frame z) (σ z) hshift (fun k => M k i) E X (B i)

private theorem checkedExpected :
  ∀ (D : Set E4) (σ : E4 → V ≃ₗᵢ[ℝ] V),
    let op : Matrix2 ≃⋆ₐ[ℂ] (SU2Model →L[ℂ] SU2Model) := Matrix.toEuclideanCLM
    let F := fun z => (σ z).toContinuousLinearEquiv.toContinuousLinearMap
    IsOpen D → ContDiffOn ℝ ∞ F D →
    ∀ (ρ₀ : Quaternion ℝ →L[ℝ] Matrix2) (ψ₀ : Matrix2 →L[ℝ] Quaternion ℝ),
      (∀ q : Quaternion ℝ,
        ρ₀ q 0 0 = (q.re : ℂ) + (q.imI : ℂ) * Complex.I ∧
        ρ₀ q 0 1 = (q.imJ : ℂ) + (q.imK : ℂ) * Complex.I ∧
        ρ₀ q 1 0 = -star (ρ₀ q 0 1) ∧ ρ₀ q 1 1 = star (ρ₀ q 0 0)) →
      (∀ A : Matrix2, ψ₀ A =
        (⟨(A 0 0).re, (A 0 0).im, (A 0 1).re, (A 0 1).im⟩ : Quaternion ℝ)) →
    ∀ (W : E4 → Type u) [∀ z, NormedAddCommGroup (W z)]
        [∀ z, InnerProductSpace ℂ (W z)] (Γ : Type u),
      (∀ z ∈ D, ∃ A B : W z ≃ₗᵢ[ℂ] SU2Model,
        ∃ (a b : Γ → V) (Z : Γ → (W z →L[ℂ] W z)),
          Function.Surjective a ∧ (∀ γ, b γ = σ z (a γ)) ∧
          (∀ γ x, ASDAdjoint.AdjointFiber.toEnd SU2Model (a γ) (A x) = A (Z γ x)) ∧
          (∀ γ x, ASDAdjoint.AdjointFiber.toEnd SU2Model (b γ) (B x) = B (Z γ x))) →
    ∃ (T : E4 → Matrix2 →L[ℝ] Matrix2)
      (frame : E4 → Quaternion ℝ ≃ₗᵢ[ℝ] Quaternion ℝ),
      ContDiffOn ℝ ∞ T D ∧
      (∀ z a, T z (matrixRead a) = matrixRead (σ z a)) ∧
      ContDiffOn ℝ ∞ (fun z => (frame z).toContinuousLinearEquiv.toContinuousLinearMap) D ∧
      (∀ q, ContDiffOn ℝ ∞ (fun z => frame z q) D) ∧
      (∀ z ∈ D,
        ∀ {Y : Type u} [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]
          (A B : Y ≃ₗᵢ[ℂ] SU2Model) {Λ : Type u} (a b : Λ → V) (Z : Λ → (Y →L[ℂ] Y)),
          Function.Surjective a → (∀ γ, b γ = σ z (a γ)) →
          (∀ γ x, ASDAdjoint.AdjointFiber.toEnd SU2Model (a γ) (A x) = A (Z γ x)) →
          (∀ γ x, ASDAdjoint.AdjointFiber.toEnd SU2Model (b γ) (B x) = B (Z γ x)) →
          ∀ M x, op (T z M) (B x) = B (A.symm (op M (A x)))) ∧
      ∀ z ∈ D, T z 1 = 1 ∧
        (∀ M N, T z (M * N) = T z M * T z N) ∧
        (∀ q, ρ₀ (frame z q) = T z (ρ₀ q)) ∧
        (∀ q w, frame z (q * w) = frame z q * frame z w) ∧
        ∀ (M : Matrix (Fin 4) (Fin 4) ℝ)
          (B E : Fin 4 → Quaternion ℝ) (X : Fin 4 → V),
          let e := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ)
          let C₀ := fun i => B i - (∑ k, M k i • frame z (E k))
          (∀ i a, matrixRead (fderiv ℝ F z (e i) a) =
            T z (∑ k, M k i • (ρ₀ (E k) * matrixRead a - matrixRead a * ρ₀ (E k))) -
            (ρ₀ (B i) * matrixRead (σ z a) - matrixRead (σ z a) * ρ₀ (B i))) →
          (∀ i x, fderiv ℝ (fun w => frame w x) z (e i) =
            frame z x * C₀ i - C₀ i * frame z x) ∧
          (∀ i, C₀ i + (∑ k, M k i • frame z (E k)) = B i) ∧
          (∀ i, C₀ i + (∑ k, M k i • frame z (E k + ψ₀ (matrixRead (X k)))) =
            B i + ψ₀ (matrixRead (∑ k, M k i • σ z (X k)))) := the_same_quaternion_frame_differentiates_the_two_actual_connection_rows.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheSameQuaternionFrameDifferentiatesTheTwoActualConnectionRows
