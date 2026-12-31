import KnotHolonomy.ProofExecution20261113.OriginalOneConstantEndGermDeterminesTheWholeMovingAdjointFrame
import KnotHolonomy.ProofExecution20261113.OriginalTheSameQuaternionFrameDifferentiatesTheTwoActualConnectionRows

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open Set Filter Matrix
open scoped _root_.Topology ContDiff BigOperators Matrix Matrix.Norms.Elementwise
open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2)
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofExecution20261113
open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4 V)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (matrixRead)
open ASDSectors (SU2Model)
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 900000
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 100000000
private abbrev actualMatrixOperatorGroup : NormedAddCommGroup (Matrix2 →L[ℝ] Matrix2) :=
  ContinuousLinearMap.toNormedAddCommGroup
attribute [local instance] actualMatrixOperatorGroup
open OriginalOneConstantEndGermDeterminesTheWholeMovingAdjointFrame
open OriginalTheSameQuaternionFrameDifferentiatesTheTwoActualConnectionRows

namespace KnotHolonomy.ProofExecution20261113.OriginalOneConstantReadSuppliesTheActualDifferentiatedQuaternionFrame

universe u

theorem one_constant_read_supplies_the_actual_differentiated_quaternion_frame :
  ∀ (D : Set E4), IsOpen D →
    ∀ (ρ₀ : Quaternion ℝ →L[ℝ] Matrix2) (ψ₀ : Matrix2 →L[ℝ] Quaternion ℝ),
      (∀ q : Quaternion ℝ,
        ρ₀ q 0 0 = (q.re : ℂ) + (q.imI : ℂ) * Complex.I ∧
        ρ₀ q 0 1 = (q.imJ : ℂ) + (q.imK : ℂ) * Complex.I ∧
        ρ₀ q 1 0 = -star (ρ₀ q 0 1) ∧ ρ₀ q 1 1 = star (ρ₀ q 0 0)) →
      (∀ A : Matrix2, ψ₀ A =
        (⟨(A 0 0).re, (A 0 0).im, (A 0 1).re, (A 0 1).im⟩ : Quaternion ℝ)) →
    ∀ (W : E4 → Type u) [∀ z, NormedAddCommGroup (W z)] [∀ z, InnerProductSpace ℂ (W z)]
      (Γ : Type u) (a b : E4 → Γ → V) (Z : ∀ z, Γ → W z →L[ℂ] W z),
      (∀ z ∈ D, ∃ A B : W z ≃ₗᵢ[ℂ] SU2Model,
        (∀ γ x, ASDAdjoint.AdjointFiber.toEnd SU2Model (a z γ) (A x) = A (Z z γ x)) ∧
        (∀ γ x, ASDAdjoint.AdjointFiber.toEnd SU2Model (b z γ) (B x) = B (Z z γ x))) →
    ∀ (M : E4 → Matrix (Fin 4) (Fin 4) ℝ) (B E : E4 → Fin 4 → Quaternion ℝ),
      let e : Fin 4 → E4 := fun i => EuclideanSpace.single i (1 : ℝ)
      (∀ z ∈ D, ∀ v : V, ∃ γ : Γ,
        (∀ᶠ y in 𝓝 z, a y γ = v) ∧
        ContDiffAt ℝ ∞ (fun y => b y γ) z ∧
        ∀ i : Fin 4, ∃ δ : Γ,
          matrixRead (a z δ) =
            ∑ k, M z k i • (ρ₀ (E z k) * matrixRead v - matrixRead v * ρ₀ (E z k)) ∧
          matrixRead (fderiv ℝ (fun y => b y γ) z (e i)) =
            matrixRead (b z δ) -
              (ρ₀ (B z i) * matrixRead (b z γ) - matrixRead (b z γ) * ρ₀ (B z i))) →
      let op : Matrix2 ≃⋆ₐ[ℂ] (SU2Model →L[ℂ] SU2Model) := Matrix.toEuclideanCLM
      ∃ (σ : E4 → V ≃ₗᵢ[ℝ] V) (T : E4 → Matrix2 →L[ℝ] Matrix2)
        (frame : E4 → Quaternion ℝ ≃ₗᵢ[ℝ] Quaternion ℝ),
        ContDiffOn ℝ ∞ (fun z => (σ z).toContinuousLinearEquiv.toContinuousLinearMap) D ∧
        (∀ z ∈ D, Function.Surjective (a z)) ∧
        (∀ z ∈ D, ∀ γ, b z γ = σ z (a z γ)) ∧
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
          ∀ X : Fin 4 → V,
            let C₀ := fun i => B z i - (∑ k, M z k i • frame z (E z k))
            (∀ i x, fderiv ℝ (fun w => frame w x) z (e i) =
              frame z x * C₀ i - C₀ i * frame z x) ∧
            (∀ i, C₀ i + (∑ k, M z k i • frame z (E z k)) = B z i) ∧
            (∀ i, C₀ i + (∑ k, M z k i • frame z (E z k + ψ₀ (matrixRead (X k)))) =
              B z i + ψ₀ (matrixRead (∑ k, M z k i • σ z (X k)))) := by
  intro D hD ρ₀ ψ₀ hρ hψ W _ _ Γ a b Z hframes M B E e hg op
  obtain ⟨σ, hF, hread, hderiv⟩ :=
    one_constant_end_germ_determines_the_whole_moving_adjoint_frame.{u}
      D hD W Γ a b Z hframes M (fun z i => ρ₀ (B z i)) (fun z k => ρ₀ (E z k)) hg
  -- Supply the same pair of readings to the quaternion reconstruction.
  have hw : ∀ z ∈ D, ∃ A B' : W z ≃ₗᵢ[ℂ] SU2Model,
      ∃ (a' b' : Γ → V) (Z' : Γ → (W z →L[ℂ] W z)),
        Function.Surjective a' ∧ (∀ γ, b' γ = σ z (a' γ)) ∧
        (∀ γ x, ASDAdjoint.AdjointFiber.toEnd SU2Model (a' γ) (A x) = A (Z' γ x)) ∧
        (∀ γ x, ASDAdjoint.AdjointFiber.toEnd SU2Model (b' γ) (B' x) = B' (Z' γ x)) := by
    intro z hz
    obtain ⟨A, B', ha, hb⟩ := hframes z hz
    exact ⟨A, B', a z, b z, Z z, (hread z hz).1, (hread z hz).2, ha, hb⟩
  obtain ⟨T, frame, hT, hmatrix, hsmooth, hq, haction, hpoint⟩ :=
    the_same_quaternion_frame_differentiates_the_two_actual_connection_rows.{u}
      D σ hD hF ρ₀ ψ₀ hρ hψ W Γ hw
  refine ⟨σ, T, frame, hF, fun z hz => (hread z hz).1, fun z hz => (hread z hz).2,
    hT, hmatrix, hsmooth, hq, haction, ?_⟩
  intro z hz
  obtain ⟨hone, hmul, hρframe, hproduct, hrows⟩ := hpoint z hz
  refine ⟨hone, hmul, hρframe, hproduct, ?_⟩
  intro X
  exact hrows (M z) (B z) (E z) X (hderiv z hz (T z) (hmatrix z))

private theorem checkedExpected :
  ∀ (D : Set E4), IsOpen D →
    ∀ (ρ₀ : Quaternion ℝ →L[ℝ] Matrix2) (ψ₀ : Matrix2 →L[ℝ] Quaternion ℝ),
      (∀ q : Quaternion ℝ,
        ρ₀ q 0 0 = (q.re : ℂ) + (q.imI : ℂ) * Complex.I ∧
        ρ₀ q 0 1 = (q.imJ : ℂ) + (q.imK : ℂ) * Complex.I ∧
        ρ₀ q 1 0 = -star (ρ₀ q 0 1) ∧ ρ₀ q 1 1 = star (ρ₀ q 0 0)) →
      (∀ A : Matrix2, ψ₀ A =
        (⟨(A 0 0).re, (A 0 0).im, (A 0 1).re, (A 0 1).im⟩ : Quaternion ℝ)) →
    ∀ (W : E4 → Type u) [∀ z, NormedAddCommGroup (W z)] [∀ z, InnerProductSpace ℂ (W z)]
      (Γ : Type u) (a b : E4 → Γ → V) (Z : ∀ z, Γ → W z →L[ℂ] W z),
      (∀ z ∈ D, ∃ A B : W z ≃ₗᵢ[ℂ] SU2Model,
        (∀ γ x, ASDAdjoint.AdjointFiber.toEnd SU2Model (a z γ) (A x) = A (Z z γ x)) ∧
        (∀ γ x, ASDAdjoint.AdjointFiber.toEnd SU2Model (b z γ) (B x) = B (Z z γ x))) →
    ∀ (M : E4 → Matrix (Fin 4) (Fin 4) ℝ) (B E : E4 → Fin 4 → Quaternion ℝ),
      let e : Fin 4 → E4 := fun i => EuclideanSpace.single i (1 : ℝ)
      (∀ z ∈ D, ∀ v : V, ∃ γ : Γ,
        (∀ᶠ y in 𝓝 z, a y γ = v) ∧
        ContDiffAt ℝ ∞ (fun y => b y γ) z ∧
        ∀ i : Fin 4, ∃ δ : Γ,
          matrixRead (a z δ) =
            ∑ k, M z k i • (ρ₀ (E z k) * matrixRead v - matrixRead v * ρ₀ (E z k)) ∧
          matrixRead (fderiv ℝ (fun y => b y γ) z (e i)) =
            matrixRead (b z δ) -
              (ρ₀ (B z i) * matrixRead (b z γ) - matrixRead (b z γ) * ρ₀ (B z i))) →
      let op : Matrix2 ≃⋆ₐ[ℂ] (SU2Model →L[ℂ] SU2Model) := Matrix.toEuclideanCLM
      ∃ (σ : E4 → V ≃ₗᵢ[ℝ] V) (T : E4 → Matrix2 →L[ℝ] Matrix2)
        (frame : E4 → Quaternion ℝ ≃ₗᵢ[ℝ] Quaternion ℝ),
        ContDiffOn ℝ ∞ (fun z => (σ z).toContinuousLinearEquiv.toContinuousLinearMap) D ∧
        (∀ z ∈ D, Function.Surjective (a z)) ∧
        (∀ z ∈ D, ∀ γ, b z γ = σ z (a z γ)) ∧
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
          ∀ X : Fin 4 → V,
            let C₀ := fun i => B z i - (∑ k, M z k i • frame z (E z k))
            (∀ i x, fderiv ℝ (fun w => frame w x) z (e i) =
              frame z x * C₀ i - C₀ i * frame z x) ∧
            (∀ i, C₀ i + (∑ k, M z k i • frame z (E z k)) = B z i) ∧
            (∀ i, C₀ i + (∑ k, M z k i • frame z (E z k + ψ₀ (matrixRead (X k)))) =
              B z i + ψ₀ (matrixRead (∑ k, M z k i • σ z (X k)))) := one_constant_read_supplies_the_actual_differentiated_quaternion_frame.{u}

end KnotHolonomy.ProofExecution20261113.OriginalOneConstantReadSuppliesTheActualDifferentiatedQuaternionFrame
