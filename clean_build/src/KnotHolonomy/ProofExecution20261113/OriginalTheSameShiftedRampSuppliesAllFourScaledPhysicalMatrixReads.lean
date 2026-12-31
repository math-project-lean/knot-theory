import KnotHolonomy.ProofExecution20261113.OriginalTheNormalizedEndRampAndItsShiftedPhysicalWindowHaveExactlyOneGaugeRow

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 159000
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 380000000

open Filter MeasureTheory
open scoped _root_.Topology Matrix Matrix.Norms.Elementwise Classical

local notation "Matrix2" => Matrix (Fin 2) (Fin 2) ℂ
local notation "E₄" => EuclideanSpace ℝ (Fin 4)
local notation "F₃" => (ℝ × EuclideanSpace ℝ (Fin 3))
local notation "ℍᵣ" => Quaternion ℝ

open KnotHolonomy.ProofExecution20261113.OriginalTheNormalizedEndRampAndItsShiftedPhysicalWindowHaveExactlyOneGaugeRow

namespace KnotHolonomy.ProofExecution20261113.OriginalTheSameShiftedRampSuppliesAllFourScaledPhysicalMatrixReads

theorem the_same_shifted_ramp_supplies_all_four_scaled_physical_matrix_reads :
  ∀ (W Vset : Set E₄), IsOpen W → MeasurableSet Vset → Vset ⊆ W →
  ∀ (χ : ℕ → E₄ → F₃) (R : E₄ → ℍᵣ ≃ₗᵢ[ℝ] ℍᵣ) (J : E₄ ≃L[ℝ] F₃)
    (g : ℕ → E₄ → ℍᵣ) (Q : ℕ → ℝ → ℝ) (η : ℝ) (q : ℕ → E₄ → ℝ),
  (∀ n, ∀ z ∈ W, q n z = Q n (χ n z).1) →
  (∀ z ∈ W, R z 1 = 1) →
  let V := fun n (p : F₃) => (1 - Q n p.1) • (η • g n (J.symm p)) + Q n p.1 • (1 : ℍᵣ)
  let G := fun n p => ‖V n p‖⁻¹ • V n p
  let W₀ := fun n z => η • R z (g n (J.symm (χ n z)))
  let V₀ := fun n z => (1 - q n z) • W₀ n z + q n z • (1 : ℍᵣ)
  let P₀ := fun n z => ‖V₀ n z‖⁻¹ • V₀ n z
  ∀ (D : ℕ → E₄ → Fin 4 → F₃) (B A Z : ℕ → E₄ → Fin 4 → ℍᵣ)
    (M : E₄ → Matrix (Fin 4) (Fin 4) ℝ) (C Bc : Fin 4 → E₄ → ℍᵣ)
    (Ac Zc : ℕ → Fin 4 → E₄ → ℍᵣ)
    (c : ℕ → ℝ) (ρ : ℍᵣ →L[ℝ] Matrix2) (mat : ℕ → Fin 4 → E₄ → Matrix2),
  (∀ n, ∀ᵐ z ∂volume.restrict Vset,
    let p := χ n z
    DifferentiableAt ℝ (G n) p ∧
    (∀ k, fderiv ℝ (G n) p (D n z k) + B n z k * G n p -
      G n p * A n z k + Z n z k * G n p = 0)) →
  (∀ n, ∀ᵐ z ∂volume.restrict Vset,
    DifferentiableAt ℝ (χ n) z ∧
    DifferentiableAt ℝ (fun w => (R w).toContinuousLinearEquiv.toContinuousLinearMap) z ∧
    (∀ x y, R z (x * y) = R z x * R z y) ∧
    (∀ x i, fderiv ℝ (fun w => R w x) z (EuclideanSpace.single i (1 : ℝ)) =
      R z x * C i z - C i z * R z x) ∧
    fderiv ℝ (J.symm ∘ χ n) z = J.symm.toContinuousLinearMap.comp (fderiv ℝ (χ n) z) ∧
    (∀ i, fderiv ℝ (J.symm ∘ χ n) z (EuclideanSpace.single i (1 : ℝ)) =
      ∑ k, M z k i • J.symm (D n z k))) →
  (∀ n, ∀ᵐ z ∂volume.restrict Vset, ∀ i,
    C i z + (∑ k, M z k i • R z (B n z k)) = Bc i z ∧
    C i z + (∑ k, M z k i • R z (A n z k)) = Ac n i z ∧
    (∑ k, M z k i • R z (Z n z k)) = Zc n i z) →
  (∀ n, ∀ᵐ z ∂volume.restrict Vset, ∀ i, mat n i z = ρ (c n • Zc n i z)) →
  ∀ n, ∀ᵐ z ∂volume.restrict Vset,
    DifferentiableAt ℝ (P₀ n) z → ‖P₀ n z‖ = 1 → ∀ i,
    mat n i z = ρ (c n • (-((fderiv ℝ (P₀ n) z (EuclideanSpace.single i (1 : ℝ)) +
      Bc i z * P₀ n z - P₀ n z * Ac n i z) * star (P₀ n z)))) := by
  intro W Vset hW hV hsub χ R J g Q η q hq hR V G W₀ V₀ P₀
    D B A Z M C Bc Ac Zc c ρ mat hgauge hframe hcoeff hmat n
  have hlocal := the_normalized_end_ramp_and_its_shifted_physical_window_have_exactly_one_gauge_row
    W hW (χ n) R J (g n) (Q n) η (q n) (hq n) hR
  filter_upwards [ae_restrict_mem (μ := volume) hV, hgauge n, hframe n, hcoeff n, hmat n]
    with z hz hg hf hc hm
  obtain ⟨hχ, hT, hmul, hderiv, hcomp, hcol⟩ := hf
  have hrow := (hlocal z (hsub hz)).2.2
    (D n z) (B n z) (A n z) (Z n z) (M z)
    (fun i => C i z) (fun i => Bc i z) (fun i => Ac n i z) (fun i => Zc n i z)
    hg.1 hg.2 hχ hT hmul hderiv hcomp hcol hc
  intro _ hu
  exact (hrow.2 hu).2 (c n) ρ (fun i => mat n i z) hm

private theorem checkedExpected :
  ∀ (W Vset : Set E₄), IsOpen W → MeasurableSet Vset → Vset ⊆ W →
  ∀ (χ : ℕ → E₄ → F₃) (R : E₄ → ℍᵣ ≃ₗᵢ[ℝ] ℍᵣ) (J : E₄ ≃L[ℝ] F₃)
    (g : ℕ → E₄ → ℍᵣ) (Q : ℕ → ℝ → ℝ) (η : ℝ) (q : ℕ → E₄ → ℝ),
  (∀ n, ∀ z ∈ W, q n z = Q n (χ n z).1) →
  (∀ z ∈ W, R z 1 = 1) →
  let V := fun n (p : F₃) => (1 - Q n p.1) • (η • g n (J.symm p)) + Q n p.1 • (1 : ℍᵣ)
  let G := fun n p => ‖V n p‖⁻¹ • V n p
  let W₀ := fun n z => η • R z (g n (J.symm (χ n z)))
  let V₀ := fun n z => (1 - q n z) • W₀ n z + q n z • (1 : ℍᵣ)
  let P₀ := fun n z => ‖V₀ n z‖⁻¹ • V₀ n z
  ∀ (D : ℕ → E₄ → Fin 4 → F₃) (B A Z : ℕ → E₄ → Fin 4 → ℍᵣ)
    (M : E₄ → Matrix (Fin 4) (Fin 4) ℝ) (C Bc : Fin 4 → E₄ → ℍᵣ)
    (Ac Zc : ℕ → Fin 4 → E₄ → ℍᵣ)
    (c : ℕ → ℝ) (ρ : ℍᵣ →L[ℝ] Matrix2) (mat : ℕ → Fin 4 → E₄ → Matrix2),
  (∀ n, ∀ᵐ z ∂volume.restrict Vset,
    let p := χ n z
    DifferentiableAt ℝ (G n) p ∧
    (∀ k, fderiv ℝ (G n) p (D n z k) + B n z k * G n p -
      G n p * A n z k + Z n z k * G n p = 0)) →
  (∀ n, ∀ᵐ z ∂volume.restrict Vset,
    DifferentiableAt ℝ (χ n) z ∧
    DifferentiableAt ℝ (fun w => (R w).toContinuousLinearEquiv.toContinuousLinearMap) z ∧
    (∀ x y, R z (x * y) = R z x * R z y) ∧
    (∀ x i, fderiv ℝ (fun w => R w x) z (EuclideanSpace.single i (1 : ℝ)) =
      R z x * C i z - C i z * R z x) ∧
    fderiv ℝ (J.symm ∘ χ n) z = J.symm.toContinuousLinearMap.comp (fderiv ℝ (χ n) z) ∧
    (∀ i, fderiv ℝ (J.symm ∘ χ n) z (EuclideanSpace.single i (1 : ℝ)) =
      ∑ k, M z k i • J.symm (D n z k))) →
  (∀ n, ∀ᵐ z ∂volume.restrict Vset, ∀ i,
    C i z + (∑ k, M z k i • R z (B n z k)) = Bc i z ∧
    C i z + (∑ k, M z k i • R z (A n z k)) = Ac n i z ∧
    (∑ k, M z k i • R z (Z n z k)) = Zc n i z) →
  (∀ n, ∀ᵐ z ∂volume.restrict Vset, ∀ i, mat n i z = ρ (c n • Zc n i z)) →
  ∀ n, ∀ᵐ z ∂volume.restrict Vset,
    DifferentiableAt ℝ (P₀ n) z → ‖P₀ n z‖ = 1 → ∀ i,
    mat n i z = ρ (c n • (-((fderiv ℝ (P₀ n) z (EuclideanSpace.single i (1 : ℝ)) +
      Bc i z * P₀ n z - P₀ n z * Ac n i z) * star (P₀ n z)))) := the_same_shifted_ramp_supplies_all_four_scaled_physical_matrix_reads

end KnotHolonomy.ProofExecution20261113.OriginalTheSameShiftedRampSuppliesAllFourScaledPhysicalMatrixReads
