import KnotHolonomy.ProofExecution20261113.OriginalTheSameGramInverseContractsEveryTransportedDeckRow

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

open KnotHolonomy.ProofExecution20261113
open scoped Matrix InnerProductSpace
local notation "Q" => Quaternion ℝ
local notation "F" => ℝ × EuclideanSpace ℝ (Fin 3)

open OriginalTheSameGramInverseContractsEveryTransportedDeckRow

namespace KnotHolonomy.ProofExecution20261113.OriginalOneOrbitRepresentativeTransfersTheFullSignedTest

-- Reindex all deck elements. The chart membership set I need not be
-- preserved by the choice of representative.
private theorem right_translate_sum
    {Γ : Type} [Fintype Γ] [Group Γ] (γ : Γ) (l₀ : Γ → ℝ) :
    (∑ δ, l₀ (δ * γ)) = ∑ δ, l₀ δ := by
  refine Fintype.sum_equiv (Equiv.mulRight γ)
    (fun δ => l₀ (δ * γ)) l₀ ?_
  intro δ
  rfl

theorem one_orbit_representative_transfers_the_full_signed_test :
    ∀ (s : ℝ), 0 < s →
    ∀ (Γ : Type) [Fintype Γ] [Group Γ] (I : Set Γ)
      (M G H : Γ → Matrix (Fin 4) (Fin 4) ℝ)
      (T : Γ → Q ≃ₗᵢ[ℝ] Q)
      (r B A : Fin 4 → Q) (E : Fin 4 → F)
      (v : Γ → Q) (L : Γ → F →L[ℝ] Q)
      (R D : Γ → Fin 4 → Q)
      (γ : Γ) (l₀ : Γ → ℝ) (U : Q) (Z : F →L[ℝ] Q),
    U = (∑ δ, v δ) → Z = (∑ δ, L δ) →
    let W := fun δ k => L δ (E k) + B k * v δ - v δ * A k
    (∀ δ ∈ I, (M δ)ᵀ * M δ = (s ^ 2) • G δ ∧ H δ * G δ = 1 ∧
      (∀ i, R δ i = ∑ k, M δ k i • T δ (r k)) ∧
      (∀ j, D δ j = ∑ k, M δ k j • T δ (W δ k)) ∧
      l₀ (δ * γ) = ∑ i, ∑ j, H δ j i * ⟪R δ i, D δ j⟫_ℝ) →
    (∀ δ ∉ I, v δ = 0 ∧ L δ = 0 ∧ l₀ (δ * γ) = 0) →
    (∑ k, ⟪r k, Z (E k) + B k * U - U * A k⟫_ℝ) =
      (s ^ 2)⁻¹ * ∑ δ, l₀ δ := by
  intro s hs Γ _ _ I M G H T r B A E v L R D γ l₀ U Z hU hZ W hon hoff
  have h := (the_same_gram_inverse_contracts_every_transported_deck_row
    s hs Γ I M G H T r B A E v L R D (fun δ => l₀ (δ * γ)) hon hoff).2
  rw [hU, hZ, h, right_translate_sum γ l₀]

private theorem checkedExpected :
  ∀ (s : ℝ), 0 < s →
    ∀ (Γ : Type) [Fintype Γ] [Group Γ] (I : Set Γ)
      (M G H : Γ → Matrix (Fin 4) (Fin 4) ℝ)
      (T : Γ → Q ≃ₗᵢ[ℝ] Q)
      (r B A : Fin 4 → Q) (E : Fin 4 → F)
      (v : Γ → Q) (L : Γ → F →L[ℝ] Q)
      (R D : Γ → Fin 4 → Q)
      (γ : Γ) (l₀ : Γ → ℝ) (U : Q) (Z : F →L[ℝ] Q),
    U = (∑ δ, v δ) → Z = (∑ δ, L δ) →
    let W := fun δ k => L δ (E k) + B k * v δ - v δ * A k
    (∀ δ ∈ I, (M δ)ᵀ * M δ = (s ^ 2) • G δ ∧ H δ * G δ = 1 ∧
      (∀ i, R δ i = ∑ k, M δ k i • T δ (r k)) ∧
      (∀ j, D δ j = ∑ k, M δ k j • T δ (W δ k)) ∧
      l₀ (δ * γ) = ∑ i, ∑ j, H δ j i * ⟪R δ i, D δ j⟫_ℝ) →
    (∀ δ ∉ I, v δ = 0 ∧ L δ = 0 ∧ l₀ (δ * γ) = 0) →
    (∑ k, ⟪r k, Z (E k) + B k * U - U * A k⟫_ℝ) =
      (s ^ 2)⁻¹ * ∑ δ, l₀ δ := one_orbit_representative_transfers_the_full_signed_test

end KnotHolonomy.ProofExecution20261113.OriginalOneOrbitRepresentativeTransfersTheFullSignedTest
