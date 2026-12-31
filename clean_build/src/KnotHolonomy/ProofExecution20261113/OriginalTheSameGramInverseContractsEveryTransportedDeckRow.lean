import KnotHolonomy.ProofExecution20261113.OriginalTheSameGramMatrixControlsBothDirectionsOfTheScaledOverlap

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

open OriginalTheSameGramMatrixControlsBothDirectionsOfTheScaledOverlap
open private gram_inverse from
  KnotHolonomy.ProofExecution20261113.OriginalTheSameGramMatrixControlsBothDirectionsOfTheScaledOverlap

namespace KnotHolonomy.ProofExecution20261113.OriginalTheSameGramInverseContractsEveryTransportedDeckRow

-- Pair each derivative column with a fixed physical residual. Keeping
-- k free lets us use the right inverse before taking the trace.
private theorem derivative_column
    (M : Matrix (Fin 4) (Fin 4) ℝ)
    (T : Q ≃ₗᵢ[ℝ] Q) (r w D : Fin 4 → Q)
    (hD : ∀ j, D j = ∑ a, M a j • T (w a))
    (k j : Fin 4) :
    ⟪T (r k), D j⟫_ℝ = ∑ a, M a j * ⟪r k, w a⟫_ℝ := by
  rw [hD j, inner_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [real_inner_smul_right, T.inner_map_map]

-- In the diagonal term, the summation index a belongs to the physical
-- derivative. The middle index j is a chart column.
private theorem diagonal_entry
    (M Z : Matrix (Fin 4) (Fin 4) ℝ)
    (c : Fin 4 → ℝ) (k : Fin 4) :
    (∑ j, Z j k * ∑ a, M a j * c a) =
      ∑ a, (M * Z) a k * c a := by
  calc
    (∑ j, Z j k * ∑ a, M a j * c a) =
        ∑ j, ∑ a, Z j k * (M a j * c a) := by
      simp only [Finset.mul_sum]
    _ = ∑ a, ∑ j, Z j k * (M a j * c a) := Finset.sum_comm
    _ = ∑ a, (M * Z) a k * c a := by
      apply Finset.sum_congr rfl
      intro a _
      rw [Matrix.mul_apply, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j _
      rw [← mul_assoc, mul_comm (Z j k)]

private theorem recover_diagonal
    (M Z : Matrix (Fin 4) (Fin 4) ℝ)
    (hright : M * Z = 1)
    (T : Q ≃ₗᵢ[ℝ] Q) (r w D : Fin 4 → Q)
    (hD : ∀ j, D j = ∑ a, M a j • T (w a))
    (k : Fin 4) :
    (∑ j, Z j k * ⟪T (r k), D j⟫_ℝ) = ⟪r k, w k⟫_ℝ := by
  calc
    (∑ j, Z j k * ⟪T (r k), D j⟫_ℝ) =
        ∑ j, Z j k * ∑ a, M a j * ⟪r k, w a⟫_ℝ := by
      apply Finset.sum_congr rfl
      intro j _
      rw [derivative_column M T r w D hD k j]
    _ = ∑ a, (M * Z) a k * ⟪r k, w a⟫_ℝ :=
      diagonal_entry M Z (fun a => ⟪r k, w a⟫_ℝ) k
    _ = ⟪r k, w k⟫_ℝ := by
      rw [hright, Finset.sum_eq_single k]
      · rw [Matrix.one_apply_eq, one_mul]
      · intro a _ ha
        rw [Matrix.one_apply_ne ha, zero_mul]
      · intro hk
        exact (hk (Finset.mem_univ k)).elim

-- Expand the j-th row of H Mᵀ against one derivative D j. The
-- coefficient H j i keeps its given order throughout the calculation.
private theorem inverse_entry
    (t : ℝ) (M H : Matrix (Fin 4) (Fin 4) ℝ)
    (j k : Fin 4) (x : ℝ) :
    (t • (H * Mᵀ)) j k * x =
      t * ∑ i, H j i * (M k i * x) := by
  rw [Matrix.smul_apply, smul_eq_mul, mul_assoc,
    Matrix.mul_apply, Finset.sum_mul]
  apply congrArg (fun y : ℝ => t * y)
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.transpose_apply, mul_assoc]

private theorem residual_column
    (M : Matrix (Fin 4) (Fin 4) ℝ)
    (T : Q ≃ₗᵢ[ℝ] Q) (r R : Fin 4 → Q)
    (hR : ∀ i, R i = ∑ k, M k i • T (r k))
    (i : Fin 4) (x : Q) :
    (∑ k, M k i * ⟪T (r k), x⟫_ℝ) = ⟪R i, x⟫_ℝ := by
  rw [hR i, sum_inner]
  apply Finset.sum_congr rfl
  intro k _
  rw [real_inner_smul_left]

private theorem inverse_row
    (t : ℝ) (M H : Matrix (Fin 4) (Fin 4) ℝ)
    (T : Q ≃ₗᵢ[ℝ] Q) (r R D : Fin 4 → Q)
    (hR : ∀ i, R i = ∑ k, M k i • T (r k))
    (j : Fin 4) :
    (∑ k, (t • (H * Mᵀ)) j k * ⟪T (r k), D j⟫_ℝ) =
      t * ∑ i, H j i * ⟪R i, D j⟫_ℝ := by
  calc
    (∑ k, (t • (H * Mᵀ)) j k * ⟪T (r k), D j⟫_ℝ) =
        ∑ k, t * ∑ i, H j i * (M k i * ⟪T (r k), D j⟫_ℝ) := by
      apply Finset.sum_congr rfl
      intro k _
      exact inverse_entry t M H j k _
    _ = t * ∑ k, ∑ i, H j i * (M k i * ⟪T (r k), D j⟫_ℝ) :=
      (Finset.mul_sum _ _ _).symm
    _ = t * ∑ i, ∑ k, H j i * (M k i * ⟪T (r k), D j⟫_ℝ) := by
      rw [Finset.sum_comm]
    _ = t * ∑ i, H j i * ⟪R i, D j⟫_ℝ := by
      apply congrArg (fun y : ℝ => t * y)
      apply Finset.sum_congr rfl
      intro i _
      rw [← Finset.mul_sum, residual_column M T r R hR i (D j)]

-- Sum first over the physical index. Only real scalars remain when
-- the residual and derivative indices are exchanged.
private theorem trace_inverse
    (t : ℝ) (M H : Matrix (Fin 4) (Fin 4) ℝ)
    (T : Q ≃ₗᵢ[ℝ] Q) (r R D : Fin 4 → Q)
    (hR : ∀ i, R i = ∑ k, M k i • T (r k)) :
    (∑ k, ∑ j, (t • (H * Mᵀ)) j k * ⟪T (r k), D j⟫_ℝ) =
      t * ∑ i, ∑ j, H j i * ⟪R i, D j⟫_ℝ := by
  calc
    (∑ k, ∑ j, (t • (H * Mᵀ)) j k * ⟪T (r k), D j⟫_ℝ) =
        ∑ j, ∑ k, (t • (H * Mᵀ)) j k * ⟪T (r k), D j⟫_ℝ :=
      Finset.sum_comm
    _ = ∑ j, t * ∑ i, H j i * ⟪R i, D j⟫_ℝ := by
      apply Finset.sum_congr rfl
      intro j _
      exact inverse_row t M H T r R D hR j
    _ = t * ∑ j, ∑ i, H j i * ⟪R i, D j⟫_ℝ :=
      (Finset.mul_sum _ _ _).symm
    _ = t * ∑ i, ∑ j, H j i * ⟪R i, D j⟫_ℝ := by
      rw [Finset.sum_comm]

private theorem local_contraction
    (s : ℝ) (hs : 0 < s)
    (M G H : Matrix (Fin 4) (Fin 4) ℝ)
    (T : Q ≃ₗᵢ[ℝ] Q) (r w R D : Fin 4 → Q)
    (hgram : Mᵀ * M = (s ^ 2) • G)
    (hinv : H * G = 1)
    (hR : ∀ i, R i = ∑ k, M k i • T (r k))
    (hD : ∀ j, D j = ∑ k, M k j • T (w k)) :
    (∑ k, ⟪r k, w k⟫_ℝ) =
      (s ^ 2)⁻¹ * ∑ i, ∑ j, H j i * ⟪R i, D j⟫_ℝ := by
  let Z := (s ^ 2)⁻¹ • (H * Mᵀ)
  have hright : M * Z = 1 :=
    (gram_inverse s hs M G H hgram hinv).2
  calc
    (∑ k, ⟪r k, w k⟫_ℝ) =
        ∑ k, ∑ j, Z j k * ⟪T (r k), D j⟫_ℝ := by
      apply Finset.sum_congr rfl
      intro k _
      exact (recover_diagonal M Z hright T r w D hD k).symm
    _ = (s ^ 2)⁻¹ * ∑ i, ∑ j, H j i * ⟪R i, D j⟫_ℝ :=
      trace_inverse (s ^ 2)⁻¹ M H T r R D hR

-- The signed products belong to different sides of v. Distribute
-- them separately so no commutation in Q is needed.
private theorem sum_test_row
    {Γ : Type} [Fintype Γ]
    (B A : Q) (e : F) (v : Γ → Q) (L : Γ → F →L[ℝ] Q) :
    (∑ δ, L δ) e + B * (∑ δ, v δ) - (∑ δ, v δ) * A =
      ∑ δ, (L δ e + B * v δ - v δ * A) := by
  rw [sum_apply, Finset.mul_sum, Finset.sum_mul,
    Finset.sum_sub_distrib, Finset.sum_add_distrib]

private theorem sum_test_pairing
    {Γ : Type} [Fintype Γ]
    (r B A : Fin 4 → Q) (E : Fin 4 → F)
    (v : Γ → Q) (L : Γ → F →L[ℝ] Q)
    (k : Fin 4) :
    ⟪r k, (∑ δ, L δ) (E k) + B k * (∑ δ, v δ) -
      (∑ δ, v δ) * A k⟫_ℝ =
      ∑ δ, ⟪r k, L δ (E k) + B k * v δ - v δ * A k⟫_ℝ := by
  rw [sum_test_row (B k) (A k) (E k) v L, inner_sum]

private theorem sum_deck_pairings
    {Γ : Type} [Fintype Γ]
    (r B A : Fin 4 → Q) (E : Fin 4 → F)
    (v : Γ → Q) (L : Γ → F →L[ℝ] Q)
    (t : ℝ) (l : Γ → ℝ)
    (h : ∀ δ, (∑ k, ⟪r k, L δ (E k) + B k * v δ - v δ * A k⟫_ℝ) =
      t * l δ) :
    (∑ k, ⟪r k, (∑ δ, L δ) (E k) + B k * (∑ δ, v δ) -
      (∑ δ, v δ) * A k⟫_ℝ) = t * ∑ δ, l δ := by
  calc
    (∑ k, ⟪r k, (∑ δ, L δ) (E k) + B k * (∑ δ, v δ) -
        (∑ δ, v δ) * A k⟫_ℝ) =
        ∑ k, ∑ δ, ⟪r k, L δ (E k) + B k * v δ - v δ * A k⟫_ℝ := by
      apply Finset.sum_congr rfl
      intro k _
      exact sum_test_pairing r B A E v L k
    _ = ∑ δ, ∑ k, ⟪r k, L δ (E k) + B k * v δ - v δ * A k⟫_ℝ :=
      Finset.sum_comm
    _ = ∑ δ, t * l δ := by
      apply Finset.sum_congr rfl
      intro δ _
      exact h δ
    _ = t * ∑ δ, l δ := (Finset.mul_sum _ _ _).symm

-- The chart equations need not hold outside I. In particular R and D
-- are completely unconstrained there.
private theorem off_chart
    (r B A : Fin 4 → Q) (E : Fin 4 → F)
    (v : Q) (L : F →L[ℝ] Q) (t l : ℝ)
    (hv : v = 0) (hL : L = 0) (hl : l = 0) :
    (∑ k, ⟪r k, L (E k) + B k * v - v * A k⟫_ℝ) = t * l := by
  rw [hl, mul_zero]
  apply Finset.sum_eq_zero
  intro k _
  simp [hv, hL]

theorem the_same_gram_inverse_contracts_every_transported_deck_row :
    ∀ (s : ℝ), 0 < s →
    ∀ (Γ : Type) [Fintype Γ] (I : Set Γ)
      (M G H : Γ → Matrix (Fin 4) (Fin 4) ℝ)
      (T : Γ → Q ≃ₗᵢ[ℝ] Q)
      (r B A : Fin 4 → Q) (E : Fin 4 → F)
      (v : Γ → Q) (L : Γ → F →L[ℝ] Q)
      (R D : Γ → Fin 4 → Q) (l : Γ → ℝ),
    let W := fun δ k => L δ (E k) + B k * v δ - v δ * A k
    (∀ δ ∈ I, (M δ)ᵀ * M δ = (s ^ 2) • G δ ∧ H δ * G δ = 1 ∧
      (∀ i, R δ i = ∑ k, M δ k i • T δ (r k)) ∧
      (∀ j, D δ j = ∑ k, M δ k j • T δ (W δ k)) ∧
      l δ = ∑ i, ∑ j, H δ j i * ⟪R δ i, D δ j⟫_ℝ) →
    (∀ δ ∉ I, v δ = 0 ∧ L δ = 0 ∧ l δ = 0) →
    (∀ δ, (∑ k, ⟪r k, W δ k⟫_ℝ) = (s ^ 2)⁻¹ * l δ) ∧
    (∑ k, ⟪r k, (∑ δ, L δ) (E k) + B k * (∑ δ, v δ) -
      (∑ δ, v δ) * A k⟫_ℝ) = (s ^ 2)⁻¹ * ∑ δ, l δ := by
  intro s hs Γ _ I M G H T r B A E v L R D l W hon hoff
  have hlocal : ∀ δ, (∑ k, ⟪r k, W δ k⟫_ℝ) = (s ^ 2)⁻¹ * l δ := by
    intro δ
    by_cases hδ : δ ∈ I
    · obtain ⟨hgram, hinv, hR, hD, hl⟩ := hon δ hδ
      rw [hl]
      exact local_contraction s hs (M δ) (G δ) (H δ) (T δ)
        r (W δ) (R δ) (D δ) hgram hinv hR hD
    · obtain ⟨hv, hL, hl⟩ := hoff δ hδ
      exact off_chart r B A E (v δ) (L δ) (s ^ 2)⁻¹ (l δ) hv hL hl
  exact ⟨hlocal, sum_deck_pairings r B A E v L (s ^ 2)⁻¹ l hlocal⟩

private theorem checkedExpected :
  ∀ (s : ℝ), 0 < s →
    ∀ (Γ : Type) [Fintype Γ] (I : Set Γ)
      (M G H : Γ → Matrix (Fin 4) (Fin 4) ℝ)
      (T : Γ → Q ≃ₗᵢ[ℝ] Q)
      (r B A : Fin 4 → Q) (E : Fin 4 → F)
      (v : Γ → Q) (L : Γ → F →L[ℝ] Q)
      (R D : Γ → Fin 4 → Q) (l : Γ → ℝ),
    let W := fun δ k => L δ (E k) + B k * v δ - v δ * A k
    (∀ δ ∈ I, (M δ)ᵀ * M δ = (s ^ 2) • G δ ∧ H δ * G δ = 1 ∧
      (∀ i, R δ i = ∑ k, M δ k i • T δ (r k)) ∧
      (∀ j, D δ j = ∑ k, M δ k j • T δ (W δ k)) ∧
      l δ = ∑ i, ∑ j, H δ j i * ⟪R δ i, D δ j⟫_ℝ) →
    (∀ δ ∉ I, v δ = 0 ∧ L δ = 0 ∧ l δ = 0) →
    (∀ δ, (∑ k, ⟪r k, W δ k⟫_ℝ) = (s ^ 2)⁻¹ * l δ) ∧
    (∑ k, ⟪r k, (∑ δ, L δ) (E k) + B k * (∑ δ, v δ) -
      (∑ δ, v δ) * A k⟫_ℝ) = (s ^ 2)⁻¹ * ∑ δ, l δ := the_same_gram_inverse_contracts_every_transported_deck_row

end KnotHolonomy.ProofExecution20261113.OriginalTheSameGramInverseContractsEveryTransportedDeckRow
