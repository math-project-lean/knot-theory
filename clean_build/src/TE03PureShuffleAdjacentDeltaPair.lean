import TE03PureShuffleAdjacentFacePair
import TE03PureShuffleFaceExpansion

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open CategoryTheory
open scoped Simplicial

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.TE03.PureAW

/-- Move only the codomain of an ordinal face back to the original
simplex grade. -/
def simplexOrdinalGradeBack {m n : ℕ} (e : m = n) : ⦋n⦌ ⟶ ⦋m⦌ :=
  eqToHom (congrArg SimplexCategory.mk e.symm)

theorem selectedSimplex_cast_grade (Z : TopCat.{0}) {r m n : ℕ}
    (e : m = n) (s : originalSimplex Z m) (f : ⦋r⦌ ⟶ ⦋n⦌) :
    selectedSimplex Z (cast (congrArg (originalSimplex Z) e) s) f =
      selectedSimplex Z s (f ≫ simplexOrdinalGradeBack e) := by
  subst n
  simp only [simplexOrdinalGradeBack, eqToHom_refl, Category.comp_id]
  rfl

theorem ordinalGradeBack_vertex_val {r m n : ℕ} (e : m = n)
    (f : ⦋r⦌ ⟶ ⦋n⦌) (t : Fin (r + 1)) :
    ((f ≫ simplexOrdinalGradeBack e).toOrderHom t).val = (f.toOrderHom t).val := by
  subst n
  simp only [simplexOrdinalGradeBack, eqToHom_refl, Category.comp_id]

/-- The literal omitted vertex, between adjacent positions i and i+1,
living in the grade used by the original face expansion. -/
def adjacentShuffleOmittedVertex {p q k : ℕ} (e : p + q = k + 1)
    (i : Fin (p + q)) : Fin (k + 2) :=
  ⟨i.val + 1, by
    have hi := i.isLt
    omega⟩

theorem adjacentShuffle_delta_avoids_vertex {p q k : ℕ} (e : p + q = k + 1)
    (i : Fin (p + q)) (t : Fin (k + 1)) :
    (((SimplexCategory.δ (adjacentShuffleOmittedVertex e i)) ≫
      simplexOrdinalGradeBack e).toOrderHom t).val ≠ i.val + 1 := by
  let d := adjacentShuffleOmittedVertex e i
  rw [ordinalGradeBack_vertex_val e (SimplexCategory.δ d) t]
  change (d.succAbove t).val ≠ d.val
  intro h
  exact Fin.succAbove_ne d t (Fin.ext h)

/-- An unlike-step pair cancels in the literal ordinary boundary
expansion at its shared omitted vertex, with the original face signs. -/
theorem adjacentShuffle_delta_terms_cancel (X Y : TopCat.{0}) {p q k : ℕ}
    (e : p + q = k + 1) (a : originalSimplex X p) (b : originalSimplex Y q)
    (i j : Fin (p + q)) (w : ShuffleWord p q) (adj : j.val = i.val + 1)
    (hu : (i ∈ w.val ∧ j ∉ w.val) ∨ (i ∉ w.val ∧ j ∈ w.val)) :
    shuffleSign (shuffleSwap i j w) •
        (((-1 : ℤ) ^ (adjacentShuffleOmittedVertex e i).val) •
          originalUnit (actualProduct X Y)
            (selectedSimplex (actualProduct X Y) (shuffleSimplexInGrade X Y e a b
              (shuffleSwap i j w)) (SimplexCategory.δ (adjacentShuffleOmittedVertex e i)))) +
      shuffleSign w •
        (((-1 : ℤ) ^ (adjacentShuffleOmittedVertex e i).val) •
          originalUnit (actualProduct X Y)
            (selectedSimplex (actualProduct X Y) (shuffleSimplexInGrade X Y e a b w)
              (SimplexCategory.δ (adjacentShuffleOmittedVertex e i)))) = 0 := by
  let d := adjacentShuffleOmittedVertex e i
  unfold shuffleSimplexInGrade
  rw [selectedSimplex_cast_grade (actualProduct X Y) e
      (shuffleSimplex X Y a b (shuffleSwap i j w)) (SimplexCategory.δ d),
    selectedSimplex_cast_grade (actualProduct X Y) e
      (shuffleSimplex X Y a b w) (SimplexCategory.δ d)]
  exact adjacentShuffle_selected_terms_cancel X Y a b i j w adj hu
    (SimplexCategory.δ d ≫ simplexOrdinalGradeBack e)
    (adjacentShuffle_delta_avoids_vertex e i) ((-1 : ℤ) ^ d.val)

#print axioms selectedSimplex_cast_grade
#print axioms adjacentShuffle_delta_avoids_vertex
#print axioms adjacentShuffle_delta_terms_cancel
end KnotHolonomy.ContractRevision20261117.SourceForward0306.TE03.PureAW
