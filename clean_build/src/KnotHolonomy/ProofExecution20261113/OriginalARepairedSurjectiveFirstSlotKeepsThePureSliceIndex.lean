import KnotHolonomy.ProofExecution20261113.OriginalASDCompactCoreShearPreservesItsActualIndex

noncomputable section

open scoped InnerProductSpace
open private actual_compact_perturbation from
  KnotHolonomy.ProofExecution20261113.OriginalASDCompactCoreShearPreservesItsActualIndex

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 14000000
set_option synthInstance.maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace KnotHolonomy.ProofExecution20261113.OriginalARepairedSurjectiveFirstSlotKeepsThePureSliceIndex

universe u

section Comparison

variable {X Y V : Type u}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The repair is compact through its own finite-dimensional image. -/
private theorem repaired_index [CompleteSpace X] [CompleteSpace Y]
    (T A : X →L[ℝ] Y) (j : V →L[ℝ] Y) (F : X →L[ℝ] V)
    (hT : T.IsFredholm)
    (hA : IsCompactOperator ((A - T : X →L[ℝ] Y) : X → Y))
    (hF : FiniteDimensional ℝ F.range) :
    (A + j.comp F).IsFredholm ∧ (A + j.comp F).index = T.index := by
  have hi : IsCompactOperator (_root_.id : F.range → F.range) :=
    (isCompactOperator_id_iff_finiteDimensional (𝕜 := ℝ)).mpr hF
  have hf : IsCompactOperator (F : X → V) :=
    (hi.comp_clm F.rangeRestrict).clm_comp F.range.subtypeL
  have hc : IsCompactOperator (((A - T) + j.comp F : X →L[ℝ] Y) : X → Y) :=
    hA.add (hf.clm_comp j)
  have h := actual_compact_perturbation T ((A - T) + j.comp F) hT hc
  have he : T + ((A - T) + j.comp F) = A + j.comp F := by abel
  rw [he] at h
  exact h

/-- Inclusion on the two nested subtypes induces the kernel map. -/
private theorem compare_kernels
    (q : Y →L[ℝ] V) (R : X →L[ℝ] V)
    (D : X →L[ℝ] Y) (L : R.ker →L[ℝ] q.ker)
    (hD : ∀ x, q (D x) = R x)
    (hL : ∀ x : R.ker, (L x).val = D x.val) :
    ∃ ek : L.ker ≃ₗ[ℝ] D.ker, ∀ x, (ek x).val = x.val.val := by
  have hz (x : L.ker) : x.val.val ∈ D.ker := by
    have hx : L x.val = 0 := x.property
    change D x.val.val = 0
    exact (hL x.val).symm.trans (congrArg (fun z : q.ker => z.val) hx)
  let f : L.ker →ₗ[ℝ] D.ker :=
    { toFun := fun x => ⟨x.val.val, hz x⟩
      map_add' := by
        intro x y
        apply Subtype.ext
        rfl
      map_smul' := by
        intro c x
        apply Subtype.ext
        rfl }
  have hinj : Function.Injective f := by
    intro x y hxy
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun z : D.ker => z.val) hxy
  have hsurj : Function.Surjective f := by
    intro x
    have hx : D x.val = 0 := x.property
    have hr : x.val ∈ R.ker := by
      change R x.val = 0
      rw [← hD, hx, map_zero]
    let z : R.ker := ⟨x.val, hr⟩
    have hl : z ∈ L.ker := by
      change L z = 0
      apply Subtype.ext
      exact (hL z).trans hx
    exact ⟨⟨z, hl⟩, rfl⟩
  exact ⟨LinearEquiv.ofBijective f ⟨hinj, hsurj⟩, fun _ => rfl⟩

/-- Each class has a representative in the pure second slot, obtained by
subtracting the image of any lift of its first coordinate. -/
private theorem compare_cokernels
    (q : Y →L[ℝ] V) (R : X →L[ℝ] V)
    (D : X →L[ℝ] Y) (L : R.ker →L[ℝ] q.ker)
    (hR : Function.Surjective R)
    (hD : ∀ x, q (D x) = R x)
    (hr : ∀ y : q.ker, y ∈ L.range ↔ y.val ∈ D.range) :
    ∃ ec : (↥q.ker ⧸ L.range) ≃ₗ[ℝ] (Y ⧸ D.range),
      ∀ y : q.ker, ec (L.range.mkQ y) = D.range.mkQ y.val := by
  let g : q.ker →ₗ[ℝ] (Y ⧸ D.range) :=
    D.range.mkQ.comp q.ker.subtype
  have hg : L.range ≤ LinearMap.ker g := by
    intro y hy
    change D.range.mkQ y.val = 0
    exact (Submodule.Quotient.mk_eq_zero D.range).mpr ((hr y).mp hy)
  let f : (↥q.ker ⧸ L.range) →ₗ[ℝ] (Y ⧸ D.range) :=
    L.range.liftQ g hg
  have hf (y : q.ker) : f (L.range.mkQ y) = D.range.mkQ y.val := rfl
  have hinj : Function.Injective f := by
    intro a b hab
    obtain ⟨y, rfl⟩ := L.range.mkQ_surjective a
    obtain ⟨z, rfl⟩ := L.range.mkQ_surjective b
    rw [hf, hf] at hab
    have hdiff : y.val - z.val ∈ D.range :=
      (Submodule.Quotient.eq D.range).mp hab
    exact (Submodule.Quotient.eq L.range).mpr ((hr (y - z)).mpr hdiff)
  have hsurj : Function.Surjective f := by
    intro a
    obtain ⟨y, rfl⟩ := D.range.mkQ_surjective a
    obtain ⟨x, hx⟩ := hR (q y)
    have hz : y - D x ∈ q.ker := by
      change q (y - D x) = 0
      rw [map_sub, hD, hx, sub_self]
    let z : q.ker := ⟨y - D x, hz⟩
    have hd : D.range.mkQ (D x) = 0 :=
      (Submodule.Quotient.mk_eq_zero D.range).mpr ⟨x, rfl⟩
    refine ⟨L.range.mkQ z, ?_⟩
    rw [hf]
    change D.range.mkQ (y - D x) = D.range.mkQ y
    rw [map_sub, hd, sub_zero]
  exact ⟨LinearEquiv.ofBijective f ⟨hinj, hsurj⟩, hf⟩

/-- The range topology is inherited by preimage. The open mapping theorem
applies to the map onto that closed range. -/
private theorem transfer_index [CompleteSpace X] [CompleteSpace Y]
    (q : Y →L[ℝ] V) (R : X →L[ℝ] V)
    (D : X →L[ℝ] Y) (L : R.ker →L[ℝ] q.ker)
    (hD : D.IsFredholm)
    (hr : ∀ y : q.ker, y ∈ L.range ↔ y.val ∈ D.range)
    (ek : L.ker ≃ₗ[ℝ] D.ker)
    (ec : (↥q.ker ⧸ L.range) ≃ₗ[ℝ] (Y ⧸ D.range)) :
    L.IsFredholm ∧ L.index = D.index := by
  have hset : (L.range : Set (↥q.ker)) =
      q.ker.subtypeL ⁻¹' (D.range : Set Y) := by
    apply Set.ext
    exact hr
  have hclosed : IsClosed (L.range : Set (↥q.ker)) := by
    rw [hset]
    exact hD.isClosed_range.preimage q.ker.subtypeL.continuous
  let _ : FiniteDimensional ℝ D.ker := hD.finite_ker
  let _ : FiniteDimensional ℝ (Y ⧸ D.range) := hD.finite_coker
  have hk : FiniteDimensional ℝ L.ker :=
    FiniteDimensional.of_surjective ek.symm.toLinearMap ek.symm.surjective
  have hc : FiniteDimensional ℝ (↥q.ker ⧸ L.range) :=
    FiniteDimensional.of_surjective ec.symm.toLinearMap ec.symm.surjective
  let _ : CompleteSpace R.ker := R.isClosed_ker.isComplete.completeSpace_coe
  let _ : CompleteSpace q.ker := q.isClosed_ker.isComplete.completeSpace_coe
  let _ : CompleteSpace L.range := hclosed.isComplete.completeSpace_coe
  let _ : CompleteSpace L.ker := L.isClosed_ker.isComplete.completeSpace_coe
  constructor
  · refine ⟨?_, hclosed, hk, hc, ?_⟩
    · apply Topology.isStrictMap_iff_isQuotientMap_rangeFactorization.mpr
      exact L.rangeRestrict.isQuotientMap (by
        intro y
        obtain ⟨x, hx⟩ := y.property
        exact ⟨x, Subtype.ext hx⟩)
    · exact ⟨L.ker.orthogonalProjectionOnto, fun x =>
        L.ker.orthogonalProjectionOnto_mem_subspace_eq_self x⟩
  · change (Module.finrank ℝ L.ker : ℤ) - Module.finrank ℝ (↥q.ker ⧸ L.range) =
      (Module.finrank ℝ D.ker : ℤ) - Module.finrank ℝ (Y ⧸ D.range)
    rw [ek.finrank_eq, ec.finrank_eq]

end Comparison

theorem a_repaired_surjective_first_slot_keeps_the_pure_slice_index :
  ∀ (X Y V : Type u)
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (T A : X →L[ℝ] Y) (q : Y →L[ℝ] V) (j : V →L[ℝ] Y) (F : X →L[ℝ] V),
    T.IsFredholm → (∀ v, q (j v) = v) →
    (∀ x, q (A x) = q (T x)) →
    IsCompactOperator ((A - T : X →L[ℝ] Y) : X → Y) →
    FiniteDimensional ℝ F.range →
    let R := q.comp T + F
    Function.Surjective R →
    let D := A + j.comp F
    ∃ proj : Y →L[ℝ] q.ker,
      (∀ y, (proj y).val = y - j (q y)) ∧
      (∀ y : q.ker, proj y.val = y) ∧
      (∀ x, q (D x) = R x) ∧ D.IsFredholm ∧ D.index = T.index ∧
      let L := (proj.comp A).comp R.ker.subtypeL
      (∀ x : R.ker, (L x).val = D x.val) ∧
      (∀ y : q.ker, y ∈ L.range ↔ y.val ∈ D.range) ∧
      L.IsFredholm ∧ L.index = T.index ∧
      ∃ (ek : L.ker ≃ₗ[ℝ] D.ker) (ec : (↥q.ker ⧸ L.range) ≃ₗ[ℝ] (Y ⧸ D.range)),
        (∀ x, (ek x).val = x.val.val) ∧
        (∀ y : q.ker, ec (L.range.mkQ y) = D.range.mkQ y.val) := by
  intro X Y V _ _ _ _ _ _ _ _ T A q j F hT hj hrow hA hF R hR D
  let P := ContinuousLinearMap.id ℝ Y - j.comp q
  have hp (y : Y) : P y ∈ q.ker := by
    change q (y - j (q y)) = 0
    rw [map_sub, hj, sub_self]
  let proj := P.codRestrict q.ker hp
  have hproj (y : Y) : (proj y).val = y - j (q y) := rfl
  have hfix (y : q.ker) : proj y.val = y := by
    have hy : q y.val = 0 := y.property
    apply Subtype.ext
    rw [hproj, hy, map_zero, sub_zero]
  have hd (x : X) : q (D x) = R x := by
    change q (A x + j (F x)) = q (T x) + F x
    rw [map_add, hj, hrow]
  obtain ⟨hD, hi⟩ := repaired_index T A j F hT hA hF
  refine ⟨proj, hproj, hfix, hd, hD, hi, ?_⟩
  let L := (proj.comp A).comp R.ker.subtypeL
  have hl (x : R.ker) : (L x).val = D x.val := by
    have hx : q (T x.val) + F x.val = 0 := x.property
    have hneg : q (A x.val) = -F x.val := by
      rw [hrow]
      exact eq_neg_of_add_eq_zero_left hx
    change (proj (A x.val)).val = A x.val + j (F x.val)
    rw [hproj, hneg, map_neg, sub_neg_eq_add]
  have hr (y : q.ker) : y ∈ L.range ↔ y.val ∈ D.range := by
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨x.val, (hl x).symm⟩
    · rintro ⟨x, hx⟩
      have hxR : x ∈ R.ker := by
        change R x = 0
        change D x = y.val at hx
        rw [← hd, hx]
        exact y.property
      let z : R.ker := ⟨x, hxR⟩
      exact ⟨z, Subtype.ext ((hl z).trans hx)⟩
  obtain ⟨ek, hk⟩ := compare_kernels q R D L hd hl
  obtain ⟨ec, hc⟩ := compare_cokernels q R D L hR hd hr
  obtain ⟨hL, he⟩ := transfer_index q R D L hD hr ek ec
  exact ⟨hl, hr, hL, he.trans hi, ek, ec, hk, hc⟩

private theorem checkedExpected :
  ∀ (X Y V : Type u)
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (T A : X →L[ℝ] Y) (q : Y →L[ℝ] V) (j : V →L[ℝ] Y) (F : X →L[ℝ] V),
    T.IsFredholm → (∀ v, q (j v) = v) →
    (∀ x, q (A x) = q (T x)) →
    IsCompactOperator ((A - T : X →L[ℝ] Y) : X → Y) →
    FiniteDimensional ℝ F.range →
    let R := q.comp T + F
    Function.Surjective R →
    let D := A + j.comp F
    ∃ proj : Y →L[ℝ] q.ker,
      (∀ y, (proj y).val = y - j (q y)) ∧
      (∀ y : q.ker, proj y.val = y) ∧
      (∀ x, q (D x) = R x) ∧ D.IsFredholm ∧ D.index = T.index ∧
      let L := (proj.comp A).comp R.ker.subtypeL
      (∀ x : R.ker, (L x).val = D x.val) ∧
      (∀ y : q.ker, y ∈ L.range ↔ y.val ∈ D.range) ∧
      L.IsFredholm ∧ L.index = T.index ∧
      ∃ (ek : L.ker ≃ₗ[ℝ] D.ker) (ec : (↥q.ker ⧸ L.range) ≃ₗ[ℝ] (Y ⧸ D.range)),
        (∀ x, (ek x).val = x.val.val) ∧
        (∀ y : q.ker, ec (L.range.mkQ y) = D.range.mkQ y.val) := a_repaired_surjective_first_slot_keeps_the_pure_slice_index.{u}

end KnotHolonomy.ProofExecution20261113.OriginalARepairedSurjectiveFirstSlotKeepsThePureSliceIndex
