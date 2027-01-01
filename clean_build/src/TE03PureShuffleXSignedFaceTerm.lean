import TE03PureShuffleFactorSimplexReadback
import TE03PureShuffleUnlikeBoundarySubsum
import TE03PureShuffleEraseInversionsX
import TE03PureShuffleFaceSignArithmetic

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open scoped Simplicial

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.TE03.PureAW

theorem shuffleX_nonterminal_coefficient {p q : ℕ} (w : ShuffleWord (p + 1) q)
    (d : Fin (p + q + 1)) (hd : d ∈ shuffleLeftStepPositions w) :
    shuffleSign w * (-1 : ℤ)^d.val =
      (-1 : ℤ)^(shuffleXFaceRank w d).val * shuffleSign (eraseShuffleX w d hd) := by
  let A := shufflePrefixCount (shuffleLeftStepPositions w) d.val
  let B := shufflePrefixCount (Finset.univ \ shuffleLeftStepPositions w) d.val
  let I := shuffleInversions (eraseShuffleX w d hd)
  have hab : A + B = d.val :=
    shufflePrefixCount_add_compl (shuffleLeftStepPositions w) d.val (Nat.le_of_lt d.isLt)
  unfold shuffleSign
  rw [shuffleInversions_eraseShuffleX w d hd]
  change (-1 : ℤ)^(I + B) * (-1 : ℤ)^d.val = (-1 : ℤ)^A * (-1 : ℤ)^I
  calc
    _ = (-1 : ℤ)^(I + B) * (-1 : ℤ)^(A + B) :=
      congrArg (fun k : ℕ => (-1 : ℤ)^(I + B) * (-1 : ℤ)^k) hab.symm
    _ = (-1 : ℤ)^I * (-1 : ℤ)^A := shuffleEraseX_face_sign I A B
    _ = _ := mul_comm _ _

theorem shuffleXLast_prefixY {p q : ℕ} (w : ShuffleWord (p + 1) q)
    (hd : Fin.last (p + q) ∈ shuffleLeftStepPositions w) :
    shufflePrefixCount (Finset.univ \ shuffleLeftStepPositions w)
      (Fin.last (p + q)).val = q := by
  let s := shuffleLeftStepPositions w
  let y : Finset (Fin (p + q + 1)) := Finset.univ \ s
  have hcard : y.card = q := by
    have h := Finset.card_sdiff_add_card_eq_card
      (show s ⊆ (Finset.univ : Finset (Fin (p + q + 1))) from Finset.subset_univ _)
    change y.card + (shuffleLeftStepPositions w).card =
      (Finset.univ : Finset (Fin (p + q + 1))).card at h
    rw [shuffleLeftStepPositions_card] at h
    simp only [Finset.card_univ, Fintype.card_fin] at h
    omega
  have hfilter : (y.filter (fun i => i.val < p + q)) = y := by
    apply Finset.ext
    intro i
    constructor
    · intro hi
      exact (Finset.mem_filter.mp hi).1
    · intro hi
      have hin : i ∉ s := (Finset.mem_sdiff.mp hi).2
      have hne : i.val ≠ p + q := by
        intro h
        have he : i = Fin.last (p + q) := Fin.ext h
        exact hin (he.symm ▸ hd)
      have hib := i.isLt
      exact Finset.mem_filter.mpr ⟨hi, by omega⟩
  change (y.filter (fun i => i.val < p + q)).card = q
  rw [hfilter]
  exact hcard

theorem shuffleX_terminal_coefficient {p q : ℕ} (w : ShuffleWord (p + 1) q)
    (hd : Fin.last (p + q) ∈ shuffleLeftStepPositions w) :
    shuffleSign w * (-1 : ℤ)^(p + q + 1) =
      (-1 : ℤ)^(p + 1) * shuffleSign (eraseShuffleX w (Fin.last (p + q)) hd) := by
  let I := shuffleInversions (eraseShuffleX w (Fin.last (p + q)) hd)
  have hinv := shuffleInversions_eraseShuffleX w (Fin.last (p + q)) hd
  rw [shuffleXLast_prefixY w hd] at hinv
  unfold shuffleSign
  rw [hinv]
  change (-1 : ℤ)^(I + q) * (-1 : ℤ)^(p + q + 1) =
    (-1 : ℤ)^(p + 1) * (-1 : ℤ)^I
  calc
    _ = (-1 : ℤ)^(I + q) * (-1 : ℤ)^((p + 1) + q) :=
      congrArg (fun k : ℕ => (-1 : ℤ)^(I + q) * (-1 : ℤ)^k) (by omega)
    _ = (-1 : ℤ)^I * (-1 : ℤ)^(p + 1) := shuffleEraseX_face_sign I (p + 1) q
    _ = _ := mul_comm _ _

/-- The actual first/interior X term is exactly the original X factor
face term with the shortened shuffle sign. -/
theorem shuffleXFace_signedTerm_nonterminal (X Y : TopCat.{0}) {p q : ℕ}
    (a : originalSimplex X (p + 1)) (b : originalSimplex Y q) (w : ShuffleWord (p + 1) q)
    (d : Fin (p + q + 1)) (hd : d ∈ shuffleLeftStepPositions w)
    (hprev : d.val = 0 ∨ ∃ i : Fin (p + q + 1), i.val + 1 = d.val ∧ i ∈ shuffleLeftStepPositions w) :
    shuffleRawBoundaryTerm X Y (shuffleXBoundaryGrade p q) a b (w, d.castSucc) =
      ((-1 : ℤ)^(shuffleXFaceRank w d).val) •
        (shuffleSign (eraseShuffleX w d hd) • originalUnit (actualProduct X Y)
          (shuffleSimplex X Y (selectedSimplex X a (SimplexCategory.δ (shuffleXFaceRank w d)))
            b (eraseShuffleX w d hd))) := by
  unfold shuffleRawBoundaryTerm
  rw [shuffleXFace_simplex_nonterminal X Y a b w d hd hprev]
  simp only [smul_smul]
  exact congrArg (fun c : ℤ => c • originalUnit (actualProduct X Y)
    (shuffleSimplex X Y (selectedSimplex X a (SimplexCategory.δ (shuffleXFaceRank w d)))
      b (eraseShuffleX w d hd))) (shuffleX_nonterminal_coefficient w d hd)

/-- The actual terminal X term is the terminal original factor
face, with the same literal signed shortened shuffle. -/
theorem shuffleXFace_signedTerm_terminal (X Y : TopCat.{0}) {p q : ℕ}
    (a : originalSimplex X (p + 1)) (b : originalSimplex Y q) (w : ShuffleWord (p + 1) q)
    (hd : Fin.last (p + q) ∈ shuffleLeftStepPositions w) :
    shuffleRawBoundaryTerm X Y (shuffleXBoundaryGrade p q) a b (w, Fin.last (p + q + 1)) =
      ((-1 : ℤ)^(Fin.last (p + 1)).val) •
        (shuffleSign (eraseShuffleX w (Fin.last (p + q)) hd) • originalUnit (actualProduct X Y)
          (shuffleSimplex X Y (selectedSimplex X a (SimplexCategory.δ (Fin.last (p + 1))))
            b (eraseShuffleX w (Fin.last (p + q)) hd))) := by
  unfold shuffleRawBoundaryTerm
  rw [shuffleXFace_simplex_terminal X Y a b w hd]
  simp only [smul_smul]
  exact congrArg (fun c : ℤ => c • originalUnit (actualProduct X Y)
    (shuffleSimplex X Y (selectedSimplex X a (SimplexCategory.δ (Fin.last (p + 1))))
      b (eraseShuffleX w (Fin.last (p + q)) hd))) (shuffleX_terminal_coefficient w hd)

#print axioms shuffleXFace_signedTerm_nonterminal
#print axioms shuffleXFace_signedTerm_terminal
end KnotHolonomy.ContractRevision20261117.SourceForward0306.TE03.PureAW
