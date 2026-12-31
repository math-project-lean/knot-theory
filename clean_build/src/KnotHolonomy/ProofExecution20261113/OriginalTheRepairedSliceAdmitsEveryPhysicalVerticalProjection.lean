import KnotHolonomy.ProofExecution20261113.OriginalARepairedSurjectiveFirstSlotKeepsThePureSliceIndex

noncomputable section

open scoped InnerProductSpace
open KnotHolonomy.ProofExecution20261113.OriginalARepairedSurjectiveFirstSlotKeepsThePureSliceIndex

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 14000000
set_option synthInstance.maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace KnotHolonomy.ProofExecution20261113.OriginalTheRepairedSliceAdmitsEveryPhysicalVerticalProjection

universe u

theorem the_repaired_slice_admits_every_physical_vertical_projection :
  ∀ (X Y V : Type u)
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (T A : X →L[ℝ] Y) (q : Y →L[ℝ] V) (j : V →L[ℝ] Y) (F : X →L[ℝ] V),
    T.IsFredholm → T.index = 1 → (∀ v, q (j v) = v) →
    (∀ x, q (A x) = q (T x)) →
    IsCompactOperator ((A - T : X →L[ℝ] Y) : X → Y) →
    FiniteDimensional ℝ F.range →
    let R := q.comp T + F
    ∀ (W : Type u) [NormedAddCommGroup W] [NormedSpace ℝ W]
      (U : W →L[ℝ] X) (e : W ≃L[ℝ] V), (∀ w, e w = R (U w)) →
    let D := A + j.comp F
    ∃ proj : Y →L[ℝ] q.ker,
      (∀ y, (proj y).val = y - j (q y)) ∧
      (∀ y : q.ker, proj y.val = y) ∧
      (∀ x, q (D x) = R x) ∧ D.IsFredholm ∧ D.index = T.index ∧
      let L := (proj.comp A).comp R.ker.subtypeL
      (∀ x : R.ker, (L x).val = D x.val) ∧
      (∀ y : q.ker, y ∈ L.range ↔ y.val ∈ D.range) ∧
      L.IsFredholm ∧ L.index = T.index ∧
      L.index = 1 ∧ FiniteDimensional ℝ (↥q.ker ⧸ L.range) ∧
      ((∀ w, proj (A (U w)) = 0) →
        ∀ v : X, ∃ k : R.ker, v - k.val = U (e.symm (R v)) ∧
          proj (A (v - k.val)) = 0) := by
  intro X Y V _ _ _ _ _ _ _ _ T A q j F hT hi hj hrow hA hF R
    W _ _ U e he D
  have hlift (y : V) : R (U (e.symm y)) = y :=
    (he (e.symm y)).symm.trans (e.apply_symm_apply y)
  have hs : Function.Surjective R := fun y => ⟨U (e.symm y), hlift y⟩
  obtain ⟨proj, hp, hfix, hd, hD, hdi, hrest⟩ :=
    a_repaired_surjective_first_slot_keeps_the_pure_slice_index
      X Y V T A q j F hT hj hrow hA hF hs
  obtain ⟨hl, hr, hL, hli, _⟩ := hrest
  refine ⟨proj, hp, hfix, hd, hD, hdi, hl, hr, hL, hli, hli.trans hi, hL.finite_coker, ?_⟩
  intro hzero v
  have hk : v - U (e.symm (R v)) ∈ R.ker := by
    change R (v - U (e.symm (R v))) = 0
    rw [map_sub, hlift, sub_self]
  let k : R.ker := ⟨v - U (e.symm (R v)), hk⟩
  have hv : v - k.val = U (e.symm (R v)) := sub_sub_cancel v _
  refine ⟨k, hv, ?_⟩
  rw [hv]
  exact hzero _

private theorem checkedExpected :
  ∀ (X Y V : Type u)
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (T A : X →L[ℝ] Y) (q : Y →L[ℝ] V) (j : V →L[ℝ] Y) (F : X →L[ℝ] V),
    T.IsFredholm → T.index = 1 → (∀ v, q (j v) = v) →
    (∀ x, q (A x) = q (T x)) →
    IsCompactOperator ((A - T : X →L[ℝ] Y) : X → Y) →
    FiniteDimensional ℝ F.range →
    let R := q.comp T + F
    ∀ (W : Type u) [NormedAddCommGroup W] [NormedSpace ℝ W]
      (U : W →L[ℝ] X) (e : W ≃L[ℝ] V), (∀ w, e w = R (U w)) →
    let D := A + j.comp F
    ∃ proj : Y →L[ℝ] q.ker,
      (∀ y, (proj y).val = y - j (q y)) ∧
      (∀ y : q.ker, proj y.val = y) ∧
      (∀ x, q (D x) = R x) ∧ D.IsFredholm ∧ D.index = T.index ∧
      let L := (proj.comp A).comp R.ker.subtypeL
      (∀ x : R.ker, (L x).val = D x.val) ∧
      (∀ y : q.ker, y ∈ L.range ↔ y.val ∈ D.range) ∧
      L.IsFredholm ∧ L.index = T.index ∧
      L.index = 1 ∧ FiniteDimensional ℝ (↥q.ker ⧸ L.range) ∧
      ((∀ w, proj (A (U w)) = 0) →
        ∀ v : X, ∃ k : R.ker, v - k.val = U (e.symm (R v)) ∧
          proj (A (v - k.val)) = 0) := the_repaired_slice_admits_every_physical_vertical_projection.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheRepairedSliceAdmitsEveryPhysicalVerticalProjection
