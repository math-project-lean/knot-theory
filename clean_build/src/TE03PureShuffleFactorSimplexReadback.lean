import TE03PureShuffleXFaceSelectors
import TE03PureShuffleYFaceSelectors

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open CategoryTheory
open scoped Simplicial

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.TE03.PureAW

/-- Compose the actual product selectors and then read an X factor
face on the genuine shorter staircase simplex. -/
theorem shuffleSimplex_of_X_selectors (X Y : TopCat.{0}) {p q : ℕ}
    (a : originalSimplex X (p+1)) (b : originalSimplex Y q)
    (w : ShuffleWord (p+1) q) (w' : ShuffleWord p q)
    (f : ⦋p+q⦌ ⟶ ⦋(p+1)+q⦌) (g : ⦋p⦌ ⟶ ⦋p+1⦌)
    (hx : f ≫ shuffleLeft (p := p+1) (q := q) w = shuffleLeft w' ≫ g)
    (hy : f ≫ shuffleRight (p := p+1) (q := q) w = shuffleRight w') :
    selectedSimplex (actualProduct X Y) (shuffleSimplex X Y a b w) f =
      shuffleSimplex X Y (selectedSimplex X a g) b w' := by
  rw [shuffleSimplex_select X Y a b w f, hx, hy]
  unfold shuffleSimplex
  rw [selectedSimplex_comp X a (shuffleLeft w') g]

theorem shuffleSimplex_of_Y_selectors (X Y : TopCat.{0}) {p q : ℕ}
    (a : originalSimplex X p) (b : originalSimplex Y (q+1))
    (w : ShuffleWord p (q+1)) (w' : ShuffleWord p q)
    (f : ⦋p+q⦌ ⟶ ⦋p+(q+1)⦌) (g : ⦋q⦌ ⟶ ⦋q+1⦌)
    (hx : f ≫ shuffleLeft (p := p) (q := q+1) w = shuffleLeft w')
    (hy : f ≫ shuffleRight (p := p) (q := q+1) w = shuffleRight w' ≫ g) :
    selectedSimplex (actualProduct X Y) (shuffleSimplex X Y a b w) f =
      shuffleSimplex X Y a (selectedSimplex Y b g) w' := by
  rw [shuffleSimplex_select X Y a b w f, hx, hy]
  unfold shuffleSimplex
  rw [selectedSimplex_comp Y b (shuffleRight w') g]

/-- Literal first/interior X product face, including the one necessary
arithmetic transport of the old bidegree. -/
theorem shuffleXFace_simplex_nonterminal (X Y : TopCat.{0}) {p q : ℕ}
    (a : originalSimplex X (p+1)) (b : originalSimplex Y q) (w : ShuffleWord (p+1) q)
    (d : Fin (p+q+1)) (hd : d ∈ shuffleLeftStepPositions w)
    (hprev : d.val=0 ∨ ∃ i : Fin (p+q+1), i.val+1=d.val ∧ i ∈ shuffleLeftStepPositions w) :
    selectedSimplex (actualProduct X Y)
        (shuffleSimplexInGrade X Y (shuffleXBoundaryGrade p q) a b w) (SimplexCategory.δ d.castSucc) =
      shuffleSimplex X Y (selectedSimplex X a (SimplexCategory.δ (shuffleXFaceRank w d)))
        b (eraseShuffleX w d hd) := by
  unfold shuffleSimplexInGrade
  rw [selectedSimplex_cast_grade (actualProduct X Y) (shuffleXBoundaryGrade p q)
    (shuffleSimplex X Y a b w) (SimplexCategory.δ d.castSucc)]
  obtain ⟨hx, hy⟩ := shuffleXFaceSelectors_nonterminal w d hd hprev
  exact shuffleSimplex_of_X_selectors X Y a b w (eraseShuffleX w d hd) _ _ hx hy

theorem shuffleXFace_simplex_terminal (X Y : TopCat.{0}) {p q : ℕ}
    (a : originalSimplex X (p+1)) (b : originalSimplex Y q) (w : ShuffleWord (p+1) q)
    (hd : Fin.last (p+q) ∈ shuffleLeftStepPositions w) :
    selectedSimplex (actualProduct X Y)
        (shuffleSimplexInGrade X Y (shuffleXBoundaryGrade p q) a b w)
          (SimplexCategory.δ (Fin.last (p+q+1))) =
      shuffleSimplex X Y (selectedSimplex X a (SimplexCategory.δ (Fin.last (p+1))))
        b (eraseShuffleX w (Fin.last (p+q)) hd) := by
  unfold shuffleSimplexInGrade
  rw [selectedSimplex_cast_grade (actualProduct X Y) (shuffleXBoundaryGrade p q)
    (shuffleSimplex X Y a b w) (SimplexCategory.δ (Fin.last (p+q+1)))]
  obtain ⟨hx, hy⟩ := shuffleXFaceSelectors_terminal w hd
  exact shuffleSimplex_of_X_selectors X Y a b w (eraseShuffleX w (Fin.last (p+q)) hd) _ _ hx hy

theorem shuffleYFace_simplex_nonterminal (X Y : TopCat.{0}) {p q : ℕ}
    (a : originalSimplex X p) (b : originalSimplex Y (q+1)) (w : ShuffleWord p (q+1))
    (d : Fin (p+q+1)) (hd : d ∉ w.val)
    (hprev : d.val=0 ∨ ∃ i : Fin (p+q+1), i.val+1=d.val ∧ i ∉ w.val) :
    selectedSimplex (actualProduct X Y) (shuffleSimplex X Y a b w) (SimplexCategory.δ d.castSucc) =
      shuffleSimplex X Y a (selectedSimplex Y b (SimplexCategory.δ (shuffleYFaceRank w d hd)))
        (eraseShuffleY w d hd) := by
  obtain ⟨hx, hy⟩ := shuffleYFaceSelectors_nonterminal w d hd hprev
  exact shuffleSimplex_of_Y_selectors X Y a b w (eraseShuffleY w d hd) _ _ hx hy

theorem shuffleYFace_simplex_terminal (X Y : TopCat.{0}) {p q : ℕ}
    (a : originalSimplex X p) (b : originalSimplex Y (q+1)) (w : ShuffleWord p (q+1))
    (hd : Fin.last (p+q) ∉ w.val) :
    selectedSimplex (actualProduct X Y) (shuffleSimplex X Y a b w)
        (SimplexCategory.δ (Fin.last (p+q+1))) =
      shuffleSimplex X Y a (selectedSimplex Y b (SimplexCategory.δ (Fin.last (q+1))))
        (eraseShuffleY w (Fin.last (p+q)) hd) := by
  obtain ⟨hx, hy⟩ := shuffleYFaceSelectors_terminal w hd
  exact shuffleSimplex_of_Y_selectors X Y a b w (eraseShuffleY w (Fin.last (p+q)) hd) _ _ hx hy

end KnotHolonomy.ContractRevision20261117.SourceForward0306.TE03.PureAW
