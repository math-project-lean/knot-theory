import CorePiece

/-! The Fredholm index from a finite-dimensional family transverse to the range. -/

noncomputable section

set_option Elab.async false
set_option debug.skipKernelTC false
set_option autoImplicit false
set_option maxRecDepth 11000
set_option maxHeartbeats 2300000

open scoped InnerProductSpace

namespace Knot036.Tail

/-- A transverse family whose image together with the operator range has trivial
orthogonal complement accounts for the whole cokernel. -/
theorem force_index {X Y E : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    (D : X →L[ℝ] Y) (hF : D.IsFredholm) (C : E →ₗ[ℝ] Y)
    (hUnique : ∀ x v, D x = C v → x = 0 ∧ v = 0)
    (hTotal : ∀ y, (∀ x, inner ℝ y (D x) = 0) →
      (∀ v, inner ℝ y (C v) = 0) → y = 0) :
    D.toLinearMap.index = -(Module.finrank ℝ E : ℤ) := by
  have hKer : D.ker = ⊥ := by
    apply (Submodule.eq_bot_iff _).mpr
    intro x hx
    have hDx : D x = 0 := hx
    exact (hUnique x 0 (hDx.trans (map_zero C).symm)).1

  let R : Submodule ℝ Y := D.range
  letI : CompleteSpace R := hF.isClosed_range.completeSpace_coe
  letI : CompleteSpace Rᗮ := R.isClosed_orthogonal.completeSpace_coe
  let L : E →ₗ[ℝ] Rᗮ := (Rᗮ).orthogonalProjectionOnto.toLinearMap.comp C
  have hInj : Function.Injective L := by
    apply LinearMap.ker_eq_bot.mp
    apply (Submodule.eq_bot_iff _).mpr
    intro v hv
    have hProj : (Rᗮ).orthogonalProjectionOnto (C v) = 0 := hv
    have hMem : C v ∈ Rᗮᗮ :=
      Submodule.orthogonalProjectionOnto_eq_zero_iff.mp hProj
    rw [R.orthogonal_orthogonal] at hMem
    obtain ⟨x, hx⟩ := hMem
    exact (hUnique x v hx).2

  have hRange : L.range = ⊤ := by
    letI : FiniteDimensional ℝ L.range := Module.Finite.range L
    letI : CompleteSpace L.range := FiniteDimensional.complete ℝ L.range
    apply Submodule.orthogonal_eq_bot_iff.mp
    apply (Submodule.eq_bot_iff _).mpr
    intro y hy
    have hD (x : X) : inner ℝ (y : Y) (D x) = 0 :=
      (R.mem_orthogonal' (y : Y)).mp y.property (D x) ⟨x, rfl⟩
    have hC (v : E) : inner ℝ (y : Y) (C v) = 0 := by
      calc
        inner ℝ (y : Y) (C v) = inner ℝ y (L v) :=
          (Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left y (C v)).symm
        _ = 0 := (L.range.mem_orthogonal' y).mp hy (L v) ⟨v, rfl⟩
    apply Subtype.ext
    simpa only [Submodule.coe_zero] using hTotal (y : Y) hD hC

  let e : E ≃ₗ[ℝ] Rᗮ :=
    LinearEquiv.ofBijective L ⟨hInj, LinearMap.range_eq_top.mp hRange⟩
  let q : (Y ⧸ R) ≃ₗ[ℝ] Rᗮ := R.quotientEquivOfIsCompl Rᗮ R.isCompl_orthogonal
  have hCokerRank : Module.finrank ℝ (Y ⧸ R) = Module.finrank ℝ E :=
    q.finrank_eq.trans e.finrank_eq.symm
  have hKerRank : Module.finrank ℝ D.ker = 0 := by
    rw [hKer]
    exact Module.finrank_zero_of_subsingleton
  change (Module.finrank ℝ D.ker : ℤ) - (Module.finrank ℝ (Y ⧸ R) : ℤ) = _
  simp only [hKerRank, hCokerRank, Nat.cast_zero, zero_sub]

/-- The cokernel test can use the exact algebraic source and target maps of a piece. -/
theorem force_index_piece {ι κ E : Type*}
    [AddCommGroup ι] [Module ℝ ι] [AddCommGroup κ] [Module ℝ κ]
    [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    (P : Excision.Piece ι κ) (hF : P.D.IsFredholm) (C : E →ₗ[ℝ] P.Y)
    (hUnique : ∀ x v, P.D x = C v → x = 0 ∧ v = 0)
    (hTotal : ∀ y, (∀ s, inner ℝ y (P.tgt (P.d s)) = 0) →
      (∀ v, inner ℝ y (C v) = 0) → y = 0) :
    P.D.toLinearMap.index = -(Module.finrank ℝ E : ℤ) := by
  apply force_index P.D hF C hUnique
  intro y hD hC
  apply hTotal y _ hC
  intro s
  rw [← P.read s]
  exact hD (P.src s)

#print axioms force_index
#print axioms force_index_piece

end Knot036.Tail
end
