import KnotHolonomy.ProofExecution20261113.OriginalTheSameCovariantPairPreservesTheFixedSliceAndPreviousRange

noncomputable section

open private compact_of_finite_range from
  KnotHolonomy.ProofExecution20261113.OriginalOneKernelPairAddsBothCovariantTargetsAtTheSameIndex

set_option autoImplicit false
set_option debug.skipKernelTC false
set_option maxRecDepth 4096
set_option maxHeartbeats 14000000

namespace KnotHolonomy.ProofExecution20261113.OriginalFinitelyManyNormalPairsFillTheSliceAtIndexTwo

universe u

private def entries {Y : Type u} (pairs : List (Y × Y)) : Set Y :=
  {y : Y | ∃ p ∈ pairs, y = p.1 ∨ y = p.2}

private theorem entries_cons {Y : Type u} (p : Y × Y) (pairs : List (Y × Y)) :
    entries (p :: pairs) = insert p.1 (insert p.2 (entries pairs)) := by
  ext y
  constructor
  · rintro ⟨q, hq, he⟩
    rcases List.mem_cons.mp hq with rfl | htail
    · exact he.elim Or.inl (fun h => Or.inr (Or.inl h))
    · exact Or.inr (Or.inr ⟨q, htail, he⟩)
  · rintro (h | h | ⟨q, hq, he⟩)
    · exact ⟨p, (by simp), Or.inl h⟩
    · exact ⟨p, (by simp), Or.inr h⟩
    · exact ⟨q, List.mem_cons_of_mem _ hq, he⟩

private theorem entries_finite {Y : Type u} (pairs : List (Y × Y)) :
    (entries pairs).Finite := by
  induction pairs with
  | nil =>
    have h : entries ([] : List (Y × Y)) = ∅ := by
      ext y
      simp [entries]
    rw [h]
    exact Set.finite_empty
  | cons p pairs ih =>
    rw [entries_cons]
    exact (ih.insert p.2).insert p.1

variable {V Y Z : Type u}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
  [AddCommGroup Z] [Module ℝ Z]

/-- The correction itself has finite range in the original output space. -/
private theorem compact_on_entries (pairs : List (Y × Y)) (L : V →L[ℝ] Y)
    (hL : ∀ v, L v ∈ Submodule.span ℝ (entries pairs)) :
    IsCompactOperator (L : V → Y) := by
  have hle : L.toLinearMap.range ≤ Submodule.span ℝ (entries pairs) := by
    rintro _ ⟨v, rfl⟩
    exact hL v
  let _ : FiniteDimensional ℝ (Submodule.span ℝ (entries pairs)) :=
    FiniteDimensional.span_of_finite ℝ (entries_finite pairs)
  let _ : FiniteDimensional ℝ L.toLinearMap.range :=
    Submodule.finiteDimensional_of_le hle
  exact compact_of_finite_range L
    (LinearMap.hasNoetherianRange_iff_range.mpr inferInstance)

/-- The new summand lives in the two head directions, while every old
summand remains in the enlarged span. -/
private theorem sum_in_entries (p : Y × Y) (pairs : List (Y × Y))
    (L A : V →L[ℝ] Y)
    (hL : ∀ v, L v ∈ Submodule.span ℝ (entries pairs))
    (hA : ∀ v, ∃ a b : ℝ, A v = a • p.1 + b • p.2) :
    ∀ v, (L + A) v ∈ Submodule.span ℝ (entries (p :: pairs)) := by
  let H := Submodule.span ℝ (entries (p :: pairs))
  have htail : Submodule.span ℝ (entries pairs) ≤ H := by
    apply Submodule.span_mono
    rintro _ ⟨q, hq, he⟩
    exact ⟨q, List.mem_cons_of_mem _ hq, he⟩
  have h₁ : p.1 ∈ H :=
    Submodule.subset_span (show p.1 ∈ entries (p :: pairs) from
      ⟨p, (by simp), Or.inl rfl⟩)
  have h₂ : p.2 ∈ H :=
    Submodule.subset_span (show p.2 ∈ entries (p :: pairs) from
      ⟨p, (by simp), Or.inr rfl⟩)
  intro v
  obtain ⟨a, b, hab⟩ := hA v
  rw [add_apply, hab]
  exact H.add_mem (htail (hL v)) (H.add_mem (H.smul_mem a h₁) (H.smul_mem b h₂))

/-- Retain the actual preimages of the old range and the listed targets.
This invariant uses no closure and allows repeated or dependent targets. -/
private theorem lift_entries (p : Y × Y) (pairs : List (Y × Y))
    (D L A : V →L[ℝ] Y)
    (hD : ∀ v, ∃ w, (D + L) w = D v)
    (htail : ∀ y ∈ entries pairs, ∃ v, (D + L) v = y)
    (hold : ∀ v, ∃ w, (D + L + A) w = (D + L) v)
    (h₁ : ∃ x, (D + L + A) x = p.1)
    (h₂ : ∃ y, (D + L + A) y = p.2) :
    (∀ v, ∃ w, (D + (L + A)) w = D v) ∧
    (∀ y ∈ entries (p :: pairs), ∃ v, (D + (L + A)) v = y) := by
  rw [← add_assoc D L A, entries_cons]
  constructor
  · intro v
    obtain ⟨w, hw⟩ := hD v
    obtain ⟨z, hz⟩ := hold w
    exact ⟨z, hz.trans hw⟩
  · rintro y (rfl | rfl | hy)
    · exact h₁
    · exact h₂
    · obtain ⟨v, hv⟩ := htail y hy
      obtain ⟨z, hz⟩ := hold v
      exact ⟨z, hz.trans hv⟩

private theorem exact_range (pairs : List (Y × Y))
    (D L : V →L[ℝ] Y)
    (hL : ∀ v, L v ∈ Submodule.span ℝ (entries pairs))
    (hD : ∀ v, ∃ w, (D + L) w = D v)
    (ht : ∀ y ∈ entries pairs, ∃ v, (D + L) v = y) :
    (D + L).range = D.range ⊔ Submodule.span ℝ (entries pairs) := by
  apply le_antisymm
  · rintro _ ⟨v, rfl⟩
    change D v + L v ∈ D.range ⊔ Submodule.span ℝ (entries pairs)
    exact Submodule.mem_sup.mpr ⟨D v, ⟨v, rfl⟩, L v, hL v, rfl⟩
  · apply sup_le
    · rintro _ ⟨v, rfl⟩
      exact hD v
    · apply Submodule.span_le.mpr
      intro y hy
      exact ht y hy

/-- The fixed complement has zero intersection with the whole kernel.
Projecting and rotating a kernel vector uses only the given readout. -/
private theorem normal_kernel
    (P J : V →L[ℝ] V) (ι : Y →ₗ[ℝ] Z) (Q K : Z →ₗ[ℝ] Z)
    (hι : Function.Injective ι) (hPP : ∀ v, P (P v) = P v)
    (F : V →L[ℝ] Y)
    (hfix : ∀ v, P v = 0 → F v = 0 → v = 0)
    (hQ : ∀ v, ι (F (P v)) = Q (ι (F v)))
    (hK : ∀ v, ι (F (J v)) = K (ι (F v))) :
    ∀ v, F v = 0 → P v = v ∧ F (J v) = 0 := by
  intro v hv
  have hproj : F (P v) = 0 := by
    apply hι
    rw [hQ, hv, map_zero, map_zero]
  have hp : P (v - P v) = 0 := by rw [map_sub, hPP, sub_self]
  have hf : F (v - P v) = 0 := by rw [map_sub, hv, hproj, sub_self]
  refine ⟨(sub_eq_zero.mp (hfix _ hp hf)).symm, ?_⟩
  apply hι
  rw [hK, hv, map_zero, map_zero]

/-- At each induction step the operator supplied to the one-pair theorem
is the actual corrected operator for the tail. -/
private theorem add_pairs :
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
      ∀ pairs : List (Y × Y),
      (∀ p ∈ pairs, Q (ι p.1) = ι p.1 ∧ Q (ι p.2) = ι p.2 ∧
        K (ι p.1) = ι p.2 ∧ K (ι p.2) = -ι p.1) →
      ∃ L : V →L[ℝ] Y,
        (∀ v, L v ∈ Submodule.span ℝ (entries pairs)) ∧
        (D + L).IsFredholm ∧ (D + L).index = 2 ∧
        (∀ v, P v = 0 → L v = 0) ∧
        (∀ v, ι (L (P v)) = Q (ι (L v))) ∧
        (∀ v, ι (L (J v)) = K (ι (L v))) ∧
        (∀ v, P v = 0 → (D + L) v = 0 → v = 0) ∧
        (∀ v, ι ((D + L) (P v)) = Q (ι ((D + L) v))) ∧
        (∀ v, ι ((D + L) (J v)) = K (ι ((D + L) v))) ∧
        (∀ v, ∃ w, (D + L) w = D v) ∧
        (∀ y ∈ entries pairs, ∃ v, (D + L) v = y) := by
  intro V Y Z _ _ _ _ _ _ _ _ P J ι Q K hι hPP hPJ hJP hJJ D hD hi
    hfix hQ hK pairs
  induction pairs with
  | nil =>
    intro _
    refine ⟨0, ?_⟩
    rw [add_zero]
    refine ⟨?_, hD, hi, ?_, ?_, ?_, hfix, hQ, hK, fun v => ⟨v, rfl⟩, ?_⟩
    · intro v
      exact Submodule.zero_mem _
    · intro v _
      rfl
    · intro v
      simp
    · intro v
      simp
    · intro y hy
      simp [entries] at hy
  | cons p pairs ih =>
    intro hpair
    have htail : ∀ q ∈ pairs, Q (ι q.1) = ι q.1 ∧ Q (ι q.2) = ι q.2 ∧
        K (ι q.1) = ι q.2 ∧ K (ι q.2) = -ι q.1 :=
      fun q hq => hpair q (List.mem_cons_of_mem _ hq)
    obtain ⟨L, hL, hFred, hIndex, hzero, hLQ, hLK,
        hfixed, hproj, hrot, hprev, hreached⟩ := ih htail
    obtain ⟨hQ₁, hQ₂, hK₁, hK₂⟩ := hpair p (by simp)
    obtain ⟨A, hFred', hIndex', hzero', hAQ, hAK, hA,
        hfixed', hproj', hrot', hold, hx, hy⟩ :=
      OriginalTheSameCovariantPairPreservesTheFixedSliceAndPreviousRange.the_same_covariant_pair_preserves_the_fixed_slice_and_previous_range
        V Y Z P J ι Q K hι hPP hPJ hJP hJJ (D + L) hFred hIndex
        hfixed hproj hrot p.1 p.2 hQ₁ hQ₂ hK₁ hK₂
    have hlift := lift_entries p pairs D L A hprev hreached hold hx hy
    refine ⟨L + A, sum_in_entries p pairs L A hL hA, ?_⟩
    rw [add_assoc D L A] at hFred' hIndex' hfixed' hproj' hrot'
    refine ⟨hFred', hIndex', ?_, ?_, ?_, hfixed', hproj', hrot', hlift⟩
    · intro v hv
      rw [add_apply, hzero v hv, hzero' v hv, add_zero]
    · intro v
      simp only [add_apply, map_add, hLQ, hAQ]
    · intro v
      simp only [add_apply, map_add, hLK, hAK]

/-- A finite list of normal pairs enlarges the range by exactly its span
through one compact covariant correction, preserving index two. -/
theorem finitely_many_normal_pairs_fill_the_slice_at_index_two :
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
      ∀ pairs : List (Y × Y),
      (∀ p ∈ pairs, Q (ι p.1) = ι p.1 ∧ Q (ι p.2) = ι p.2 ∧
        K (ι p.1) = ι p.2 ∧ K (ι p.2) = -ι p.1) →
      let targets := {y : Y | ∃ p ∈ pairs, y = p.1 ∨ y = p.2}
      let H := Submodule.span ℝ targets
      ∃ L : V →L[ℝ] Y,
        (∀ v, L v ∈ H) ∧ IsCompactOperator (L : V → Y) ∧
        (D + L).IsFredholm ∧ (D + L).index = 2 ∧
        (∀ v, P v = 0 → L v = 0) ∧
        (∀ v, ι (L (P v)) = Q (ι (L v))) ∧
        (∀ v, ι (L (J v)) = K (ι (L v))) ∧
        (∀ v, (D + L) v = 0 → P v = v ∧ (D + L) (J v) = 0) ∧
        ((D + L).range = D.range ⊔ H) := by
  intro V Y Z _ _ _ _ _ _ _ _ P J ι Q K hι hPP hPJ hJP hJJ D hD hi
    hfix hQ hK pairs hpairs
  obtain ⟨L, hL, hFred, hIndex, hzero, hLQ, hLK,
      hfixed, hproj, hrot, hprev, hreached⟩ :=
    add_pairs V Y Z P J ι Q K hι hPP hPJ hJP hJJ D hD hi hfix hQ hK pairs hpairs
  exact ⟨L, hL, compact_on_entries pairs L hL, hFred, hIndex, hzero, hLQ, hLK,
    normal_kernel P J ι Q K hι hPP (D + L) hfixed hproj hrot,
    exact_range pairs D L hL hprev hreached⟩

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
      ∀ pairs : List (Y × Y),
      (∀ p ∈ pairs, Q (ι p.1) = ι p.1 ∧ Q (ι p.2) = ι p.2 ∧
        K (ι p.1) = ι p.2 ∧ K (ι p.2) = -ι p.1) →
      let targets := {y : Y | ∃ p ∈ pairs, y = p.1 ∨ y = p.2}
      let H := Submodule.span ℝ targets
      ∃ L : V →L[ℝ] Y,
        (∀ v, L v ∈ H) ∧ IsCompactOperator (L : V → Y) ∧
        (D + L).IsFredholm ∧ (D + L).index = 2 ∧
        (∀ v, P v = 0 → L v = 0) ∧
        (∀ v, ι (L (P v)) = Q (ι (L v))) ∧
        (∀ v, ι (L (J v)) = K (ι (L v))) ∧
        (∀ v, (D + L) v = 0 → P v = v ∧ (D + L) (J v) = 0) ∧
        ((D + L).range = D.range ⊔ H) := finitely_many_normal_pairs_fill_the_slice_at_index_two.{u}

end KnotHolonomy.ProofExecution20261113.OriginalFinitelyManyNormalPairsFillTheSliceAtIndexTwo
