import KnotHolonomy.ProofExecution20261113.OriginalASDParametrixGlobalGluing
import KnotHolonomy.Analysis.FredholmIndexConstancy

noncomputable section

open scoped InnerProductSpace LinearMap.FiniteRangeSetoid
open private isFredholm_of_compact_parametrices from
  KnotHolonomy.ProofExecution20261113.OriginalASDParametrixGlobalGluing

set_option autoImplicit false
set_option debug.skipKernelTC false
set_option maxRecDepth 4096
set_option maxHeartbeats 14000000

namespace KnotHolonomy.ProofExecution20261113.OriginalOneKernelPairAddsBothCovariantTargetsAtTheSameIndex

universe u

/-- The finite-dimensional range carries the compact identity through the same map. -/
private theorem compact_of_finite_range {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : E →L[ℝ] F) (hL : L.toLinearMap.HasNoetherianRange) :
    IsCompactOperator (L : E → F) := by
  let _ : IsNoetherian ℝ L.range := hL.isNoetherian_range
  have hId : IsCompactOperator (_root_.id : L.range → L.range) :=
    (isCompactOperator_id_iff_finiteDimensional (𝕜 := ℝ)).mpr inferInstance
  exact (hId.comp_clm L.rangeRestrict).clm_comp L.range.subtypeL

/-- Keep the actual quasi-inverse and its two compact defects along the real line. -/
private theorem actual_compact_perturbation {U V : Type*}
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    (T C : U →L[ℝ] V) (hT : T.IsFredholm) (hC : IsCompactOperator (C : U → V)) :
    (T + C).IsFredholm ∧ (T + C).index = T.index := by
  obtain ⟨R, hR⟩ := hT.exists_isQuasiInverse
  have hLeft : IsCompactOperator
      ((ContinuousLinearMap.id ℝ U - R.comp T : U →L[ℝ] U) : U → U) :=
    compact_of_finite_range _ (LinearMap.FiniteRangeSetoid.equiv_iff_hasNoetherianRange.mp (Setoid.comm.mp hR.1.equiv))
  have hRight : IsCompactOperator
      ((ContinuousLinearMap.id ℝ V - T.comp R : V →L[ℝ] V) : V → V) :=
    compact_of_finite_range _ (LinearMap.FiniteRangeSetoid.equiv_iff_hasNoetherianRange.mp (Setoid.comm.mp hR.2.equiv))
  have hPath (t : ℝ) : (T + t • C).IsFredholm := by
    have hCt : IsCompactOperator ((t • C : U →L[ℝ] V) : U → V) := hC.smul t
    apply isFredholm_of_compact_parametrices (T + t • C) R R
    · change IsCompactOperator
        ((ContinuousLinearMap.id ℝ U - R.comp (T + t • C) : U →L[ℝ] U) : U → U)
      rw [ContinuousLinearMap.comp_add, sub_add_eq_sub_sub]
      exact hLeft.sub (hCt.clm_comp R)
    · change IsCompactOperator
        ((ContinuousLinearMap.id ℝ V - (T + t • C).comp R : V →L[ℝ] V) : V → V)
      rw [ContinuousLinearMap.add_comp, sub_add_eq_sub_sub]
      exact hRight.sub (hCt.comp_clm R)
  have hContinuous : Continuous (fun t : ℝ => T + t • C) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hIndex := KnotHolonomy.Analysis.FredholmIndexConstancy.index_eq
    (fun t : ℝ => T + t • C) hContinuous hPath 1 0
  exact ⟨by simpa only [one_smul] using hPath 1,
    by simpa only [one_smul, zero_smul, add_zero] using hIndex⟩

section

variable {V Y Z : Type u}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
  [AddCommGroup Z] [Module ℝ Z]

/-- Use the index in the original spaces, before applying the readout. -/
private theorem nonzero_kernel_vector
    (D : V →L[ℝ] Y) (hD : D.IsFredholm) (hi : D.index = 2) :
    ∃ k : V, k ≠ 0 ∧ D k = 0 := by
  let _ : FiniteDimensional ℝ D.ker := hD.finite_ker
  change (Module.finrank ℝ D.ker : ℤ) - Module.finrank ℝ (Y ⧸ D.range) = 2 at hi
  have hpos : 0 < Module.finrank ℝ D.ker := by omega
  obtain ⟨x, hx⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hpos
  refine ⟨x.val, ?_, x.property⟩
  intro h
  exact hx (Subtype.ext h)

/-- The part left over after projection is killed by both P and D. -/
private theorem kernel_pair
    (P J : V →L[ℝ] V) (ι : Y →ₗ[ℝ] Z) (Q K : Z →ₗ[ℝ] Z)
    (hι : Function.Injective ι) (hPP : ∀ v, P (P v) = P v)
    (D : V →L[ℝ] Y) (hD : D.IsFredholm) (hi : D.index = 2)
    (hfix : ∀ v, P v = 0 → D v = 0 → v = 0)
    (hQ : ∀ v, ι (D (P v)) = Q (ι (D v)))
    (hK : ∀ v, ι (D (J v)) = K (ι (D v))) :
    ∃ k : V, k ≠ 0 ∧ P k = k ∧ D k = 0 ∧ D (J k) = 0 := by
  obtain ⟨k, hk, hDk⟩ := nonzero_kernel_vector D hD hi
  have hDP : D (P k) = 0 := by
    apply hι
    rw [hQ, hDk, map_zero, map_zero]
  have hDJ : D (J k) = 0 := by
    apply hι
    rw [hK, hDk, map_zero, map_zero]
  have hp : P (k - P k) = 0 := by
    rw [map_sub, hPP, sub_self]
  have hd : D (k - P k) = 0 := by
    rw [map_sub, hDk, hDP, sub_self]
  exact ⟨k, hk, (sub_eq_zero.mp (hfix _ hp hd)).symm, hDk, hDJ⟩

/-- Normalize by the combined squared norms, allowing J to distort the norm. -/
private def first_coordinate (P J : V →L[ℝ] V) (k : V) : V →L[ℝ] ℝ :=
  (‖k‖ ^ 2 + ‖J k‖ ^ 2)⁻¹ •
    ((innerSL ℝ k).comp P + (innerSL ℝ (J k)).comp J)

private theorem first_coordinate_apply (P J : V →L[ℝ] V) (k v : V) :
    first_coordinate P J k v =
      (‖k‖ ^ 2 + ‖J k‖ ^ 2)⁻¹ * (⟪k, P v⟫_ℝ + ⟪J k, J v⟫_ℝ) := by
  rfl

private theorem first_coordinate_on_pair
    (P J : V →L[ℝ] V) (k : V) (hk : k ≠ 0) (hPk : P k = k)
    (hPJ : ∀ v, P (J v) = J v) (hJJ : ∀ v, J (J v) = -P v) :
    first_coordinate P J k k = 1 ∧ first_coordinate P J k (J k) = 0 := by
  have hpos : 0 < ‖k‖ ^ 2 + ‖J k‖ ^ 2 :=
    add_pos_of_pos_of_nonneg (pow_pos (norm_pos_iff.mpr hk) 2) (sq_nonneg _)
  constructor
  · rw [first_coordinate_apply, hPk, real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq, inv_mul_cancel₀ hpos.ne']
  · rw [first_coordinate_apply, hPJ, hJJ, hPk, inner_neg_right,
      real_inner_comm k (J k), add_neg_cancel, mul_zero]

/-- The other coordinate is forced by the sign in the square of J. -/
private theorem coordinates
    (P J : V →L[ℝ] V) (k : V) (hk : k ≠ 0) (hPk : P k = k)
    (hPP : ∀ v, P (P v) = P v) (hPJ : ∀ v, P (J v) = J v)
    (hJP : ∀ v, J (P v) = J v) (hJJ : ∀ v, J (J v) = -P v) :
    ∃ a b : V →L[ℝ] ℝ,
      a k = 1 ∧ b k = 0 ∧ a (J k) = 0 ∧ b (J k) = 1 ∧
      (∀ v, a (P v) = a v) ∧ (∀ v, b (P v) = b v) ∧
      (∀ v, a (J v) = -b v) ∧ (∀ v, b (J v) = a v) := by
  let a := first_coordinate P J k
  let b := -(a.comp J)
  obtain ⟨hak, haJk⟩ := first_coordinate_on_pair P J k hk hPk hPJ hJJ
  have ha : ∀ v, a (P v) = a v := by
    intro v
    unfold a
    rw [first_coordinate_apply, first_coordinate_apply, hPP, hJP]
  have hb (v : V) : b v = -a (J v) := rfl
  have hbJ (v : V) : b (J v) = a v := by
    rw [hb, hJJ, map_neg, neg_neg, ha]
  refine ⟨a, b, hak, ?_, haJk, (hbJ k).trans hak, ha, ?_, ?_, hbJ⟩
  · rw [hb]
    exact (congrArg Neg.neg haJk).trans neg_zero
  · intro v
    rw [hb, hb, hJP]
  · intro v
    rw [hb, neg_neg]

/-- Check the two identities only after applying the given injective readout. -/
private theorem pair_covariance
    (P J : V →L[ℝ] V) (ι : Y →ₗ[ℝ] Z) (Q K : Z →ₗ[ℝ] Z)
    (T S : Y) (hQT : Q (ι T) = ι T) (hQS : Q (ι S) = ι S)
    (hKT : K (ι T) = ι S) (hKS : K (ι S) = -ι T)
    (a b : V →L[ℝ] ℝ) (L : V →L[ℝ] Y)
    (hL : ∀ v, L v = a v • T + b v • S)
    (haP : ∀ v, a (P v) = a v) (hbP : ∀ v, b (P v) = b v)
    (haJ : ∀ v, a (J v) = -b v) (hbJ : ∀ v, b (J v) = a v) :
    (∀ v, P v = 0 → L v = 0) ∧
    (∀ v, ι (L (P v)) = Q (ι (L v))) ∧
    (∀ v, ι (L (J v)) = K (ι (L v))) := by
  have hLP (v : V) : L (P v) = L v := by
    rw [hL, hL, haP, hbP]
  refine ⟨?_, ?_, ?_⟩
  · intro v hv
    rw [← hLP v, hv, map_zero]
  · intro v
    rw [hLP, hL]
    simp only [map_add, map_smul, hQT, hQS]
  · intro v
    rw [hL, hL, haJ, hbJ]
    simp only [map_add, map_smul, hKT, hKS]
    rw [neg_smul, smul_neg, add_comm]

/-- The range bound also covers zero or linearly dependent targets. -/
private theorem pair_has_finite_range
    (a b : V →L[ℝ] ℝ) (T S : Y) (L : V →L[ℝ] Y)
    (hL : ∀ v, L v = a v • T + b v • S) :
    L.toLinearMap.HasNoetherianRange := by
  let W := Submodule.span ℝ ({T, S} : Set Y)
  have hT : T ∈ W := Submodule.subset_span (by simp)
  have hS : S ∈ W := Submodule.subset_span (by simp)
  have hle : L.toLinearMap.range ≤ W := by
    rintro _ ⟨v, rfl⟩
    change L v ∈ W
    rw [hL]
    exact W.add_mem (W.smul_mem _ hT) (W.smul_mem _ hS)
  let _ : FiniteDimensional ℝ W :=
    FiniteDimensional.span_of_finite ℝ ((Set.finite_singleton S).insert T)
  let _ : FiniteDimensional ℝ L.toLinearMap.range :=
    Submodule.finiteDimensional_of_le hle
  exact LinearMap.hasNoetherianRange_iff_range.mpr inferInstance

/-- Evaluate on the kernel pair, then lift each old value using that very pair. -/
private theorem recover_old_values
    (D L : V →L[ℝ] Y) (J : V →L[ℝ] V) (k : V)
    (T S : Y) (a b : V →L[ℝ] ℝ)
    (hDk : D k = 0) (hDJk : D (J k) = 0)
    (hak : a k = 1) (hbk : b k = 0) (haJk : a (J k) = 0) (hbJk : b (J k) = 1)
    (hL : ∀ v, L v = a v • T + b v • S) :
    (D + L) k = T ∧ (D + L) (J k) = S ∧
    ∀ v, (D + L) (v - a v • k - b v • J k) = D v := by
  have hT : (D + L) k = T := by
    rw [add_apply, hDk, zero_add, hL, hak, hbk,
      one_smul, zero_smul, add_zero]
  have hS : (D + L) (J k) = S := by
    rw [add_apply, hDJk, zero_add, hL, haJk, hbJk,
      zero_smul, one_smul, zero_add]
  refine ⟨hT, hS, ?_⟩
  intro v
  calc
    (D + L) (v - a v • k - b v • J k) =
        (D + L) v - a v • (D + L) k - b v • (D + L) (J k) := by
          rw [map_sub, map_sub, map_smul, map_smul]
    _ = D v + L v - (a v • T + b v • S) := by
          rw [hT, hS, add_apply, sub_add_eq_sub_sub]
    _ = D v := by rw [← hL, add_sub_cancel_right]

end

/-- A single rank-at-most-two correction realizes both targets and retains every
old image vector. The operators on the readout space need no lift to Y. -/
theorem one_kernel_pair_adds_both_covariant_targets_at_the_same_index :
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
      ∃ (k : V) (a b : V →L[ℝ] ℝ) (L : V →L[ℝ] Y),
        k ≠ 0 ∧ P k = k ∧ D k = 0 ∧ D (J k) = 0 ∧
        (∀ v, L v = a v • T + b v • S) ∧
        (D + L).IsFredholm ∧ (D + L).index = 2 ∧
        (∀ v, P v = 0 → L v = 0) ∧
        (∀ v, ι (L (P v)) = Q (ι (L v))) ∧
        (∀ v, ι (L (J v)) = K (ι (L v))) ∧
        (D + L) k = T ∧ (D + L) (J k) = S ∧
        ∀ v, (D + L) (v - a v • k - b v • J k) = D v := by
  intro V Y Z _ _ _ _ _ _ _ _ P J ι Q K hι hPP hPJ hJP hJJ D hD hi
    hfix hQ hK T S hQT hQS hKT hKS
  obtain ⟨k, hk, hPk, hDk, hDJk⟩ :=
    kernel_pair P J ι Q K hι hPP D hD hi hfix hQ hK
  obtain ⟨a, b, hak, hbk, haJk, hbJk, haP, hbP, haJ, hbJ⟩ :=
    coordinates P J k hk hPk hPP hPJ hJP hJJ
  let L : V →L[ℝ] Y := a.smulRight T + b.smulRight S
  have hL (v : V) : L v = a v • T + b v • S := rfl
  have hCompact : IsCompactOperator (L : V → Y) :=
    compact_of_finite_range L (pair_has_finite_range a b T S L hL)
  obtain ⟨hFred, hIndex⟩ := actual_compact_perturbation D L hD hCompact
  obtain ⟨hzero, hLQ, hLK⟩ :=
    pair_covariance P J ι Q K T S hQT hQS hKT hKS a b L hL haP hbP haJ hbJ
  refine ⟨k, a, b, L, hk, hPk, hDk, hDJk, hL, hFred, hIndex.trans hi,
    hzero, hLQ, hLK, ?_⟩
  exact recover_old_values D L J k T S a b hDk hDJk hak hbk haJk hbJk hL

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
      ∃ (k : V) (a b : V →L[ℝ] ℝ) (L : V →L[ℝ] Y),
        k ≠ 0 ∧ P k = k ∧ D k = 0 ∧ D (J k) = 0 ∧
        (∀ v, L v = a v • T + b v • S) ∧
        (D + L).IsFredholm ∧ (D + L).index = 2 ∧
        (∀ v, P v = 0 → L v = 0) ∧
        (∀ v, ι (L (P v)) = Q (ι (L v))) ∧
        (∀ v, ι (L (J v)) = K (ι (L v))) ∧
        (D + L) k = T ∧ (D + L) (J k) = S ∧
        ∀ v, (D + L) (v - a v • k - b v • J k) = D v := one_kernel_pair_adds_both_covariant_targets_at_the_same_index.{u}

end KnotHolonomy.ProofExecution20261113.OriginalOneKernelPairAddsBothCovariantTargetsAtTheSameIndex
