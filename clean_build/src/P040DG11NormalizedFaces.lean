import P040DG11NormalizedTwo

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 200000
open CategoryTheory
open scoped Simplicial
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P040DG11
open DG01

def TwoNormalized (S : SSet.{0}) (a : qCochain S 2) : Prop :=
  ∀ (s : S _⦋1⦌) (i : Fin 2), qValue S 2 a (qSelect S (SimplexCategory.σ i) s) = 0

theorem normalizedTwo_normalized (S : SSet.{0}) (a : qCochain S 2)
    (closed : (S.chainComplex coeff).d 3 2 ≫ a = 0) : TwoNormalized S (normalizedTwo S a) :=
  normalizedTwo_degenerate S a closed

def endpointOrdinal {n : ℕ} (f : ⦋2⦌ ⟶ ⦋n⦌) : ⦋1⦌ ⟶ ⦋n⦌ :=
  SimplexCategory.mkHom ⟨fun i => if i = 0 then f.toOrderHom 0 else f.toOrderHom 2, by
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact le_refl _
    · exact f.toOrderHom.monotone (by decide : (0:Fin 3) ≤ 2)
    · exact False.elim (by simpa using hij)
    · exact le_refl _⟩

theorem ordinal_factor_left_repeat {n : ℕ} (f : ⦋2⦌ ⟶ ⦋n⦌)
    (rep : f.toOrderHom 0 = f.toOrderHom 1) :
    f = SimplexCategory.σ (0:Fin 2) ≫ endpointOrdinal f := by
  apply SimplexCategory.Hom.ext
  ext j
  fin_cases j
  · rfl
  · exact congrArg Fin.val rep.symm
  · rfl

theorem ordinal_factor_right_repeat {n : ℕ} (f : ⦋2⦌ ⟶ ⦋n⦌)
    (rep : f.toOrderHom 1 = f.toOrderHom 2) :
    f = SimplexCategory.σ (1:Fin 2) ≫ endpointOrdinal f := by
  apply SimplexCategory.Hom.ext
  ext j
  fin_cases j
  · rfl
  · exact congrArg Fin.val rep
  · rfl

/-- Every actual face with two adjacent repeated vertices is annihilated
by the proved normalized cochain, in the original unnormalized complex. -/
theorem normalized_face_zero (S : SSet.{0}) (a : qCochain S 2)
    (normal : TwoNormalized S a) {n : ℕ} (s : S _⦋n⦌) (f : ⦋2⦌ ⟶ ⦋n⦌)
    (rep : f.toOrderHom 0 = f.toOrderHom 1 ∨ f.toOrderHom 1 = f.toOrderHom 2) :
    qValue S 2 a (qSelect S f s) = 0 := by
  rcases rep with h | h
  · rw [ordinal_factor_left_repeat f h,←qSelect_comp]
    exact normal _ 0
  · rw [ordinal_factor_right_repeat f h,←qSelect_comp]
    exact normal _ 1

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P040DG11
