import TE03PureShuffleEraseFaceCoordinates

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open CategoryTheory
open scoped Simplicial

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.TE03.PureAW

private theorem shuffleYFace_mem {p q : ℕ} (w : ShuffleWord p (q + 1))
    (d : Fin (p + q + 1)) (hd : d ∉ w.val) : d ∈ shuffleYPositions (p := p) (q := q+1) w :=
  Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hd⟩

theorem shuffleYPositions_eraseShuffleY {p q : ℕ} (w : ShuffleWord p (q + 1))
    (d : Fin (p + q + 1)) (hd : d ∉ w.val) :
    shuffleYPositions (eraseShuffleY w d hd) =
      eraseShuffleStepPositions d (shuffleYPositions (p := p) (q := q+1) w) :=
  (eraseShuffleStepPositions_compl d w.val).symm

private theorem shufflePrefixCount_full {n : ℕ} (s : Finset (Fin n)) :
    shufflePrefixCount s n = s.card := by
  change (s.filter (fun i => i.val < n)).card = s.card
  apply congrArg Finset.card
  apply Finset.ext
  intro i
  simp only [Finset.mem_filter]
  exact ⟨And.left, fun h => ⟨h, i.isLt⟩⟩

/-- The literal omitted Y factor vertex for the face immediately
before the deleted Y step (first vertex or after another Y). -/
def shuffleYFaceRank {p q : ℕ} (w : ShuffleWord p (q + 1))
    (d : Fin (p + q + 1)) (hd : d ∉ w.val) : Fin (q + 2) :=
  ⟨shufflePrefixCount (shuffleYPositions (p := p) (q := q+1) w) d.val, by
    have hp := shuffleErase_prefix_strict (shuffleYPositions (p := p) (q := q+1) w) (Nat.le_of_lt d.isLt)
      d (shuffleYFace_mem w d hd) (Nat.le_refl _) d.isLt
    have hcap : shufflePrefixCount (shuffleYPositions (p := p) (q := q+1) w)
        (p+q+1) = q+1 :=
      (shufflePrefixCount_full (n := p+q+1) (shuffleYPositions (p := p) (q := q+1) w)).trans
        (shuffleYPositions_card (p := p) (q := q+1) w)
    rw [hcap] at hp
    omega⟩

/-- For a Y step at the first position or preceded by another Y,
delete the product vertex just before the step. The unchanged X
selector and the Y selector with its actual factor omission are both
literal ordinal identities on the original staircase. -/
theorem shuffleYFaceSelectors_nonterminal {p q : ℕ} (w : ShuffleWord p (q + 1))
    (d : Fin (p + q + 1)) (hd : d ∉ w.val)
    (hprev : d.val = 0 ∨ ∃ i : Fin (p + q + 1), i.val + 1 = d.val ∧ i ∉ w.val) :
    SimplexCategory.δ d.castSucc ≫ shuffleLeft (p := p) (q := q+1) w = shuffleLeft (eraseShuffleY w d hd) ∧
      SimplexCategory.δ d.castSucc ≫ shuffleRight (p := p) (q := q+1) w =
        shuffleRight (eraseShuffleY w d hd) ≫ SimplexCategory.δ (shuffleYFaceRank w d hd) := by
  constructor
  · apply SimplexCategory.Hom.ext
    ext t
    change shufflePrefixCount w.val (d.castSucc.succAbove t).val =
      shufflePrefixCount (eraseShuffleStepPositions d w.val) t.val
    rw [skip_value]
    exact eraseUnchosenPrefix_delta d w.val hd t.val
  · apply SimplexCategory.Hom.ext
    ext t
    change shufflePrefixCount (shuffleYPositions (p := p) (q := q+1) w) (d.castSucc.succAbove t).val =
      ((shuffleYFaceRank w d hd).succAbove
        ((shuffleRight (eraseShuffleY w d hd)).toOrderHom t)).val
    simp only [skip_value]
    change shufflePrefixCount (shuffleYPositions (p := p) (q := q+1) w) (if t.val < d.val then t.val else t.val + 1) =
      if shufflePrefixCount (shuffleYPositions (eraseShuffleY w d hd)) t.val <
          shufflePrefixCount (shuffleYPositions (p := p) (q := q+1) w) d.val then
        shufflePrefixCount (shuffleYPositions (eraseShuffleY w d hd)) t.val
      else shufflePrefixCount (shuffleYPositions (eraseShuffleY w d hd)) t.val + 1
    rw [shuffleYPositions_eraseShuffleY w d hd]
    have hprevY : d.val = 0 ∨ ∃ i : Fin (p + q + 1), i.val + 1 = d.val ∧ i ∈ shuffleYPositions (p := p) (q := q+1) w := by
      rcases hprev with h | ⟨i, he, hi⟩
      · exact Or.inl h
      · exact Or.inr ⟨i, he, shuffleYFace_mem w i hi⟩
    exact eraseChosenPrefix_delta d (shuffleYPositions (p := p) (q := q+1) w) (shuffleYFace_mem w d hd) hprevY t.val

/-- At the last product vertex, delete the last Y step and omit the
last Y factor vertex. All retained old cutoffs are before the hole. -/
theorem shuffleYFaceSelectors_terminal {p q : ℕ} (w : ShuffleWord p (q + 1))
    (hd : Fin.last (p + q) ∉ w.val) :
    SimplexCategory.δ (Fin.last (p + q + 1)) ≫ shuffleLeft (p := p) (q := q+1) w =
        shuffleLeft (eraseShuffleY w (Fin.last (p + q)) hd) ∧
      SimplexCategory.δ (Fin.last (p + q + 1)) ≫ shuffleRight (p := p) (q := q+1) w =
        shuffleRight (eraseShuffleY w (Fin.last (p + q)) hd) ≫
          SimplexCategory.δ (Fin.last (q + 1)) := by
  let d := Fin.last (p + q)
  constructor
  · apply SimplexCategory.Hom.ext
    ext t
    change shufflePrefixCount w.val ((Fin.last (p + q + 1)).succAbove t).val =
      shufflePrefixCount (eraseShuffleStepPositions d w.val) t.val
    have ht : t.val < (Fin.last (p + q + 1)).val := t.isLt
    rw [skip_value, ite_eq_left ht]
    exact (eraseShufflePrefix_before d w.val t.val (Nat.le_of_lt_succ t.isLt)).symm
  · apply SimplexCategory.Hom.ext
    ext t
    let y := (shuffleRight (eraseShuffleY w d hd)).toOrderHom t
    change shufflePrefixCount (shuffleYPositions (p := p) (q := q+1) w) ((Fin.last (p + q + 1)).succAbove t).val =
      ((Fin.last (q + 1)).succAbove y).val
    have ht : t.val < (Fin.last (p + q + 1)).val := t.isLt
    have hy : y.val < (Fin.last (q + 1)).val := y.isLt
    simp only [skip_value, ite_eq_left ht, ite_eq_left hy]
    change shufflePrefixCount (shuffleYPositions (p := p) (q := q+1) w) t.val =
      shufflePrefixCount (shuffleYPositions (eraseShuffleY w d hd)) t.val
    rw [shuffleYPositions_eraseShuffleY w d hd]
    exact (eraseShufflePrefix_before d (shuffleYPositions (p := p) (q := q+1) w) t.val
      (Nat.le_of_lt_succ t.isLt)).symm

#print axioms shuffleYFaceSelectors_nonterminal
#print axioms shuffleYFaceSelectors_terminal
end KnotHolonomy.ContractRevision20261117.SourceForward0306.TE03.PureAW
