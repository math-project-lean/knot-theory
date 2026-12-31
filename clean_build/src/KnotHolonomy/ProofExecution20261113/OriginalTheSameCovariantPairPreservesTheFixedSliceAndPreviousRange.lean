import KnotHolonomy.ProofExecution20261113.OriginalOneKernelPairAddsBothCovariantTargetsAtTheSameIndex

noncomputable section

set_option autoImplicit false
set_option debug.skipKernelTC false
set_option maxRecDepth 4096
set_option maxHeartbeats 14000000

namespace KnotHolonomy.ProofExecution20261113.OriginalTheSameCovariantPairPreservesTheFixedSliceAndPreviousRange

universe u

/-- The updated operator can be used at the next target pair with the same
readout, the same fixed slice and all previously reached values. -/
theorem the_same_covariant_pair_preserves_the_fixed_slice_and_previous_range :
    ∀ (V Y Z : Type u)
      [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
      [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
      [AddCommGroup Z] [Module ℝ Z]
      (P J : V →L[ℝ] V) (ι : Y →ₗ[ℝ] Z) (Q K : Z →ₗ[ℝ] Z),
      Function.Injective ι →
      (∀ v, P (P v) = P v) →
      (∀ v, P (J v) = J v) →
      (∀ v, J (P v) = J v) →
      (∀ v, J (J v) = -P v) →
      ∀ D : V →L[ℝ] Y, D.IsFredholm → D.index = 2 →
      (∀ v, P v = 0 → D v = 0 → v = 0) →
      (∀ v, ι (D (P v)) = Q (ι (D v))) →
      (∀ v, ι (D (J v)) = K (ι (D v))) →
      ∀ T S : Y, Q (ι T) = ι T → Q (ι S) = ι S →
      K (ι T) = ι S → K (ι S) = -ι T →
      ∃ L : V →L[ℝ] Y,
        (D + L).IsFredholm ∧ (D + L).index = 2 ∧
        (∀ v, P v = 0 → L v = 0) ∧
        (∀ v, ι (L (P v)) = Q (ι (L v))) ∧
        (∀ v, ι (L (J v)) = K (ι (L v))) ∧
        (∀ v, ∃ a b : ℝ, L v = a • T + b • S) ∧
        (∀ v, P v = 0 → (D + L) v = 0 → v = 0) ∧
        (∀ v, ι ((D + L) (P v)) = Q (ι ((D + L) v))) ∧
        (∀ v, ι ((D + L) (J v)) = K (ι ((D + L) v))) ∧
        (∀ v, ∃ w, (D + L) w = D v) ∧
        (∃ x, (D + L) x = T) ∧ (∃ y, (D + L) y = S) := by
  intro V Y Z _ _ _ _ _ _ _ _ P J ι Q K hι hPP hPJ hJP hJJ D hD hi
    hfix hQ hK T S hQT hQS hKT hKS
  obtain ⟨k, a, b, L, _, _, _, _, hL, hFred, hIndex, hzero, hLQ, hLK,
      hT, hS, hOld⟩ :=
    OriginalOneKernelPairAddsBothCovariantTargetsAtTheSameIndex.one_kernel_pair_adds_both_covariant_targets_at_the_same_index
      V Y Z P J ι Q K hι hPP hPJ hJP hJJ D hD hi hfix hQ hK T S hQT hQS hKT hKS
  refine ⟨L, hFred, hIndex, hzero, hLQ, hLK, ?_, ?_, ?_, ?_, ?_,
    ⟨k, hT⟩, ⟨J k, hS⟩⟩
  · intro v
    exact ⟨a v, b v, hL v⟩
  · intro v hv he
    rw [add_apply, hzero v hv, add_zero] at he
    exact hfix v hv he
  · intro v
    simp only [add_apply, map_add, hQ, hLQ]
  · intro v
    simp only [add_apply, map_add, hK, hLK]
  · intro v
    exact ⟨v - a v • k - b v • J k, hOld v⟩

private theorem checkedExpected :
  ∀ (V Y Z : Type u)
      [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
      [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
      [AddCommGroup Z] [Module ℝ Z]
      (P J : V →L[ℝ] V) (ι : Y →ₗ[ℝ] Z) (Q K : Z →ₗ[ℝ] Z),
      Function.Injective ι →
      (∀ v, P (P v) = P v) →
      (∀ v, P (J v) = J v) →
      (∀ v, J (P v) = J v) →
      (∀ v, J (J v) = -P v) →
      ∀ D : V →L[ℝ] Y, D.IsFredholm → D.index = 2 →
      (∀ v, P v = 0 → D v = 0 → v = 0) →
      (∀ v, ι (D (P v)) = Q (ι (D v))) →
      (∀ v, ι (D (J v)) = K (ι (D v))) →
      ∀ T S : Y, Q (ι T) = ι T → Q (ι S) = ι S →
      K (ι T) = ι S → K (ι S) = -ι T →
      ∃ L : V →L[ℝ] Y,
        (D + L).IsFredholm ∧ (D + L).index = 2 ∧
        (∀ v, P v = 0 → L v = 0) ∧
        (∀ v, ι (L (P v)) = Q (ι (L v))) ∧
        (∀ v, ι (L (J v)) = K (ι (L v))) ∧
        (∀ v, ∃ a b : ℝ, L v = a • T + b • S) ∧
        (∀ v, P v = 0 → (D + L) v = 0 → v = 0) ∧
        (∀ v, ι ((D + L) (P v)) = Q (ι ((D + L) v))) ∧
        (∀ v, ι ((D + L) (J v)) = K (ι ((D + L) v))) ∧
        (∀ v, ∃ w, (D + L) w = D v) ∧
        (∃ x, (D + L) x = T) ∧ (∃ y, (D + L) y = S) := the_same_covariant_pair_preserves_the_fixed_slice_and_previous_range.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheSameCovariantPairPreservesTheFixedSliceAndPreviousRange
