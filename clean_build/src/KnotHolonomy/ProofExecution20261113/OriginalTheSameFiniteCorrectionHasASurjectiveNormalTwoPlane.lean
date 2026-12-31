import KnotHolonomy.ProofExecution20261113.OriginalFinitelyManyNormalPairsFillTheSliceAtIndexTwo

noncomputable section

set_option autoImplicit false
set_option debug.skipKernelTC false
set_option maxRecDepth 4096
set_option maxHeartbeats 14000000

namespace KnotHolonomy.ProofExecution20261113.OriginalTheSameFiniteCorrectionHasASurjectiveNormalTwoPlane

universe u

variable {V Y Z : Type u}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
  [AddCommGroup Z] [Module ℝ Z]

private theorem first_components_suffice (pairs : List (Y × Y))
    (D L : V →L[ℝ] Y)
    (hfill : D.range ⊔ Submodule.span ℝ {y : Y | ∃ p ∈ pairs, y = p.1} = ⊤)
    (hr : (D + L).range =
      D.range ⊔ Submodule.span ℝ {y : Y | ∃ p ∈ pairs, y = p.1 ∨ y = p.2}) :
    (D + L).range = ⊤ := by
  rw [hr]
  apply top_unique
  rw [← hfill]
  refine sup_le_sup le_rfl ?_
  apply Submodule.span_mono
  rintro _ ⟨p, hp, he⟩
  exact ⟨p, hp, Or.inl he⟩

private theorem plane_of_full_range (F : V →L[ℝ] Y)
    (hi : F.index = 2) (hr : F.range = ⊤) :
    Function.Surjective F ∧ Module.finrank ℝ F.ker = 2 := by
  have htop : F.toLinearMap.range = ⊤ := hr
  refine ⟨LinearMap.range_eq_top.mp htop, ?_⟩
  change (Module.finrank ℝ F.ker : ℤ) - Module.finrank ℝ (Y ⧸ F.range) = 2 at hi
  have hc : Module.finrank ℝ (Y ⧸ F.range) = 0 := by
    rw [hr]
    exact Module.finrank_zero_of_subsingleton
  rw [hc] at hi
  omega

private theorem rotated_correction
    (P J : V →L[ℝ] V) (ι : Y →ₗ[ℝ] Z) (K : Z →ₗ[ℝ] Z)
    (hPP : ∀ v, P (P v) = P v) (L : V →L[ℝ] Y)
    (hzero : ∀ v, P v = 0 → L v = 0)
    (hK : ∀ v, ι (L (J v)) = K (ι (L v))) :
    ∀ (v : V) (c s : ℝ), ι (L (v - P v + c • P v + s • J v)) =
      c • ι (L v) + s • K (ι (L v)) := by
  intro v c s
  have hrest : L (v - P v) = 0 :=
    hzero _ (by rw [map_sub, hPP, sub_self])
  have hproj : L (P v) = L v := by
    rw [map_sub] at hrest
    exact (sub_eq_zero.mp hrest).symm
  simp only [map_add, hrest, zero_add, map_smul, hproj, hK]

/-- Spanning the missing directions by the first components gives a
surjection with a normal two-dimensional kernel for the same correction. -/
theorem the_same_finite_correction_has_a_surjective_normal_two_plane :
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
      D.range ⊔ Submodule.span ℝ {y : Y | ∃ p ∈ pairs, y = p.1} = ⊤ →
      let targets := {y : Y | ∃ p ∈ pairs, y = p.1 ∨ y = p.2}
      let H := Submodule.span ℝ targets
      ∃ L : V →L[ℝ] Y,
        (∀ v, L v ∈ H) ∧ IsCompactOperator (L : V → Y) ∧
        (D + L).IsFredholm ∧ (D + L).index = 2 ∧
        (∀ v, P v = 0 → L v = 0) ∧
        (∀ v, ι (L (P v)) = Q (ι (L v))) ∧
        (∀ v, ι (L (J v)) = K (ι (L v))) ∧
        (∀ v, (D + L) v = 0 → P v = v ∧ (D + L) (J v) = 0) ∧
        Function.Surjective (D + L) ∧ Module.finrank ℝ (D + L).ker = 2 ∧
        ∀ (v : V) (c s : ℝ), ι (L (v - P v + c • P v + s • J v)) =
          c • ι (L v) + s • K (ι (L v)) := by
  intro V Y Z _ _ _ _ _ _ _ _ P J ι Q K hι hPP hPJ hJP hJJ D hD hi
    hfix hQ hK pairs hpairs hfill
  obtain ⟨L, hL, hcompact, hFred, hIndex, hzero, hLQ, hLK, hkernel, hr⟩ :=
    OriginalFinitelyManyNormalPairsFillTheSliceAtIndexTwo.finitely_many_normal_pairs_fill_the_slice_at_index_two
      V Y Z P J ι Q K hι hPP hPJ hJP hJJ D hD hi hfix hQ hK pairs hpairs
  have htop := first_components_suffice pairs D L hfill hr
  obtain ⟨hsurj, hdim⟩ := plane_of_full_range (D + L) hIndex htop
  exact ⟨L, hL, hcompact, hFred, hIndex, hzero, hLQ, hLK, hkernel,
    hsurj, hdim, rotated_correction P J ι K hPP L hzero hLK⟩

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
      D.range ⊔ Submodule.span ℝ {y : Y | ∃ p ∈ pairs, y = p.1} = ⊤ →
      let targets := {y : Y | ∃ p ∈ pairs, y = p.1 ∨ y = p.2}
      let H := Submodule.span ℝ targets
      ∃ L : V →L[ℝ] Y,
        (∀ v, L v ∈ H) ∧ IsCompactOperator (L : V → Y) ∧
        (D + L).IsFredholm ∧ (D + L).index = 2 ∧
        (∀ v, P v = 0 → L v = 0) ∧
        (∀ v, ι (L (P v)) = Q (ι (L v))) ∧
        (∀ v, ι (L (J v)) = K (ι (L v))) ∧
        (∀ v, (D + L) v = 0 → P v = v ∧ (D + L) (J v) = 0) ∧
        Function.Surjective (D + L) ∧ Module.finrank ℝ (D + L).ker = 2 ∧
        ∀ (v : V) (c s : ℝ), ι (L (v - P v + c • P v + s • J v)) =
          c • ι (L v) + s • K (ι (L v)) := the_same_finite_correction_has_a_surjective_normal_two_plane.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheSameFiniteCorrectionHasASurjectiveNormalTwoPlane
