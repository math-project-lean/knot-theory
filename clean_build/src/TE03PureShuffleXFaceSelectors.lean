import TE03PureShuffleEraseFaceCoordinates
import TE03PureShuffleAdjacentDeltaPair

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open CategoryTheory
open scoped Simplicial

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.TE03.PureAW

theorem shuffleXBoundaryGrade (p q : ℕ) : (p+1)+q = p+q+1 := by omega

theorem shufflePrefixCount_cast_positions {m n : ℕ} (e : m = n)
    (s : Finset (Fin m)) (k : ℕ) :
    shufflePrefixCount (cast (congrArg (fun v => Finset (Fin v)) e) s) k =
      shufflePrefixCount s k := by
  subst n
  rfl

theorem shufflePrefixCount_cast_compl_positions {m n : ℕ} (e : m = n)
    (s : Finset (Fin m)) (k : ℕ) :
    shufflePrefixCount (Finset.univ \
        cast (congrArg (fun v => Finset (Fin v)) e) s) k =
      shufflePrefixCount (Finset.univ \ s) k := by
  subst n
  rfl

theorem shuffleLeftPositions_prefix {p q : ℕ} (w : ShuffleWord (p+1) q) (k : ℕ) :
    shufflePrefixCount (shuffleLeftStepPositions w) k = shufflePrefixCount w.val k :=
  shufflePrefixCount_cast_positions (shuffleXBoundaryGrade p q) w.val k

theorem shuffleLeftPositions_compl_prefix {p q : ℕ} (w : ShuffleWord (p+1) q) (k : ℕ) :
    shufflePrefixCount (Finset.univ \ shuffleLeftStepPositions w) k =
      shufflePrefixCount (shuffleYPositions w) k :=
  shufflePrefixCount_cast_compl_positions (shuffleXBoundaryGrade p q) w.val k

theorem shuffleYPositions_eraseShuffleX {p q : ℕ} (w : ShuffleWord (p+1) q)
    (d : Fin (p+q+1)) (hd : d ∈ shuffleLeftStepPositions w) :
    shuffleYPositions (eraseShuffleX w d hd) =
      eraseShuffleStepPositions d (Finset.univ \ shuffleLeftStepPositions w) :=
  (eraseShuffleStepPositions_compl d (shuffleLeftStepPositions w)).symm

/-- Genuine omitted X-factor vertex, immediately before chosen step d. -/
def shuffleXFaceRank {p q : ℕ} (w : ShuffleWord (p+1) q)
    (d : Fin (p+q+1)) : Fin (p+2) :=
  ⟨shufflePrefixCount (shuffleLeftStepPositions w) d.val, by
    have hc : shufflePrefixCount (shuffleLeftStepPositions w) d.val ≤
        (shuffleLeftStepPositions w).card :=
      Finset.card_le_card (Finset.filter_subset _ _)
    rw [shuffleLeftStepPositions_card] at hc
    omega⟩

/-- At the first or same-letter interior X face, first erase the
chosen X and then omit its literal factor vertex. The Y map is fixed. -/
theorem shuffleXFaceSelectors_nonterminal {p q : ℕ} (w : ShuffleWord (p+1) q)
    (d : Fin (p+q+1)) (hd : d ∈ shuffleLeftStepPositions w)
    (hprev : d.val = 0 ∨ ∃ i : Fin (p+q+1), i.val+1 = d.val ∧ i ∈ shuffleLeftStepPositions w) :
    (SimplexCategory.δ d.castSucc ≫ simplexOrdinalGradeBack (shuffleXBoundaryGrade p q)) ≫
        shuffleLeft w =
      shuffleLeft (eraseShuffleX w d hd) ≫ SimplexCategory.δ (shuffleXFaceRank w d) ∧
    (SimplexCategory.δ d.castSucc ≫ simplexOrdinalGradeBack (shuffleXBoundaryGrade p q)) ≫
        shuffleRight w =
      shuffleRight (eraseShuffleX w d hd) := by
  let e := shuffleXBoundaryGrade p q
  constructor
  · apply SimplexCategory.Hom.ext
    ext t
    change shufflePrefixCount w.val
      (((SimplexCategory.δ d.castSucc) ≫ simplexOrdinalGradeBack e).toOrderHom t).val =
      ((shuffleXFaceRank w d).succAbove
        ((shuffleLeft (eraseShuffleX w d hd)).toOrderHom t)).val
    rw [ordinalGradeBack_vertex_val e (SimplexCategory.δ d.castSucc) t,
      ← shuffleLeftPositions_prefix w]
    change shufflePrefixCount (shuffleLeftStepPositions w) (d.castSucc.succAbove t).val =
      ((shuffleXFaceRank w d).succAbove
        ((shuffleLeft (eraseShuffleX w d hd)).toOrderHom t)).val
    simp only [skip_value]
    exact eraseChosenPrefix_delta d (shuffleLeftStepPositions w) hd hprev t.val
  · apply SimplexCategory.Hom.ext
    ext t
    change shufflePrefixCount (shuffleYPositions w)
      (((SimplexCategory.δ d.castSucc) ≫ simplexOrdinalGradeBack e).toOrderHom t).val =
      shufflePrefixCount (shuffleYPositions (eraseShuffleX w d hd)) t.val
    rw [ordinalGradeBack_vertex_val e (SimplexCategory.δ d.castSucc) t,
      ← shuffleLeftPositions_compl_prefix w, shuffleYPositions_eraseShuffleX w d hd]
    change shufflePrefixCount (Finset.univ \ shuffleLeftStepPositions w)
        (d.castSucc.succAbove t).val =
      shufflePrefixCount (eraseShuffleStepPositions d
        (Finset.univ \ shuffleLeftStepPositions w)) t.val
    rw [skip_value]
    exact eraseUnchosenPrefix_delta d (Finset.univ \ shuffleLeftStepPositions w)
      (fun h => (Finset.mem_sdiff.mp h).2 hd) t.val

/-- At a terminal X face the omitted factor vertex is the last one. -/
theorem shuffleXFaceSelectors_terminal {p q : ℕ} (w : ShuffleWord (p+1) q)
    (hd : Fin.last (p+q) ∈ shuffleLeftStepPositions w) :
    (SimplexCategory.δ (Fin.last (p+q+1)) ≫ simplexOrdinalGradeBack (shuffleXBoundaryGrade p q)) ≫
        shuffleLeft w =
      shuffleLeft (eraseShuffleX w (Fin.last (p+q)) hd) ≫ SimplexCategory.δ (Fin.last (p+1)) ∧
    (SimplexCategory.δ (Fin.last (p+q+1)) ≫ simplexOrdinalGradeBack (shuffleXBoundaryGrade p q)) ≫
        shuffleRight w =
      shuffleRight (eraseShuffleX w (Fin.last (p+q)) hd) := by
  let e := shuffleXBoundaryGrade p q
  let d := Fin.last (p+q)
  constructor
  · apply SimplexCategory.Hom.ext
    ext t
    let a := (shuffleLeft (eraseShuffleX w d hd)).toOrderHom t
    change shufflePrefixCount w.val
      (((SimplexCategory.δ (Fin.last (p+q+1))) ≫ simplexOrdinalGradeBack e).toOrderHom t).val =
      ((Fin.last (p+1)).succAbove a).val
    rw [ordinalGradeBack_vertex_val e (SimplexCategory.δ (Fin.last (p+q+1))) t,
      ← shuffleLeftPositions_prefix w]
    change shufflePrefixCount (shuffleLeftStepPositions w)
        ((Fin.last (p+q+1)).succAbove t).val = ((Fin.last (p+1)).succAbove a).val
    have ht : t.val < (Fin.last (p+q+1)).val := t.isLt
    have ha : a.val < (Fin.last (p+1)).val := a.isLt
    simp only [skip_value, ite_eq_left ht, ite_eq_left ha]
    exact (eraseShufflePrefix_before d (shuffleLeftStepPositions w) t.val
      (Nat.le_of_lt_succ t.isLt)).symm
  · apply SimplexCategory.Hom.ext
    ext t
    change shufflePrefixCount (shuffleYPositions w)
      (((SimplexCategory.δ (Fin.last (p+q+1))) ≫ simplexOrdinalGradeBack e).toOrderHom t).val =
      shufflePrefixCount (shuffleYPositions (eraseShuffleX w d hd)) t.val
    rw [ordinalGradeBack_vertex_val e (SimplexCategory.δ (Fin.last (p+q+1))) t,
      ← shuffleLeftPositions_compl_prefix w, shuffleYPositions_eraseShuffleX w d hd]
    change shufflePrefixCount (Finset.univ \ shuffleLeftStepPositions w)
        ((Fin.last (p+q+1)).succAbove t).val =
      shufflePrefixCount (eraseShuffleStepPositions d
        (Finset.univ \ shuffleLeftStepPositions w)) t.val
    have ht : t.val < (Fin.last (p+q+1)).val := t.isLt
    rw [skip_value, ite_eq_left ht]
    exact (eraseShufflePrefix_before d (Finset.univ \ shuffleLeftStepPositions w) t.val
      (Nat.le_of_lt_succ t.isLt)).symm

end KnotHolonomy.ContractRevision20261117.SourceForward0306.TE03.PureAW
