import TE03PureShuffleChosenLabelReadback
import TE03PureShuffleXSignedFaceTerm
import TE03PureShuffleYSignedFaceTerm

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open scoped Simplicial

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.TE03.PureAW
open KnotHolonomy.Topology.SingularLoopClass

def shuffleXRawFactorLabel {p q : ℕ}
    (u : ShuffleXBoundaryLabel (shuffleXBoundaryGrade p q)) : ShuffleWord p q × Fin (p+2) :=
  shuffleChosenXTargetEquiv p q (shuffleChosenFaceForward (shuffleXRawChosenEquiv p q u))

def shuffleYRawFactorLabel {p q : ℕ}
    (u : ShuffleYBoundaryLabel (shuffleYBoundaryGrade p q)) : ShuffleWord p q × Fin (q+2) :=
  shuffleChosenYTargetEquiv p q (shuffleChosenFaceForward (shuffleYRawChosenEquiv p q u))

def shuffleXFactorTerm (X Y : TopCat.{0}) {p q : ℕ}
    (a : originalSimplex X (p+1)) (b : originalSimplex Y q)
    (v : ShuffleWord p q × Fin (p+2)) :
    (chainComplexQ (actualProduct X Y)).X (p+q) :=
  (-1:ℤ)^v.2.val • (shuffleSign v.1 • originalUnit (actualProduct X Y)
    (shuffleSimplex X Y (selectedSimplex X a (SimplexCategory.δ v.2)) b v.1))

def shuffleYFactorTerm (X Y : TopCat.{0}) {p q : ℕ}
    (a : originalSimplex X p) (b : originalSimplex Y (q+1))
    (v : ShuffleWord p q × Fin (q+2)) :
    (chainComplexQ (actualProduct X Y)).X (p+q) :=
  (-1:ℤ)^p • ((-1:ℤ)^v.2.val • (shuffleSign v.1 • originalUnit (actualProduct X Y)
    (shuffleSimplex X Y a (selectedSimplex Y b (SimplexCategory.δ v.2)) v.1)))

private theorem eraseShuffleX_index_eq {p q : ℕ} (w : ShuffleWord (p+1) q)
    {i j : Fin (p+q+1)} (e : i=j)
    (hi : i ∈ shuffleLeftStepPositions w) (hj : j ∈ shuffleLeftStepPositions w) :
    eraseShuffleX w i hi = eraseShuffleX w j hj := by
  subst j
  rfl

private theorem eraseShuffleY_index_eq {p q : ℕ} (w : ShuffleWord p (q+1))
    {i j : Fin (p+q+1)} (e : i=j) (hi : i ∉ w.val) (hj : j ∉ w.val) :
    eraseShuffleY w i hi = eraseShuffleY w j hj := by
  subst j
  rfl

/-- The literal raw X boundary summand is the indicated shortened
factor face, with its original integer coefficient. -/
theorem shuffleXRawFactorTerm_reindex (X Y : TopCat.{0}) {p q : ℕ}
    (a : originalSimplex X (p+1)) (b : originalSimplex Y q)
    (u : ShuffleXBoundaryLabel (shuffleXBoundaryGrade p q)) :
    shuffleRawBoundaryTerm X Y (shuffleXBoundaryGrade p q) a b u.val =
      shuffleXFactorTerm X Y a b (shuffleXRawFactorLabel u) := by
  let w := u.val.1
  let v := u.val.2
  let d := shuffleChosenDeletionStep v
  let s := shuffleLeftStepPositions w
  have hc : shuffleChosenAt s v := (shuffleXRawChosen_iff w v).mp u.property
  have hd : d ∈ s := hc.2
  have hword : (shuffleXRawFactorLabel u).1 = eraseShuffleX w d hd := rfl
  by_cases hlast : v.val = p+q+1
  · have hv : v = Fin.last (p+q+1) := Fin.ext hlast
    have hstep : d = Fin.last (p+q) := (shuffleChosenSteps_last v hlast).2
    have hselected := hstep ▸ hd
    have hwt : (shuffleXRawFactorLabel u).1 = eraseShuffleX w (Fin.last (p+q)) hselected :=
      hword.trans (eraseShuffleX_index_eq w hstep hd hselected)
    have hr : (shuffleXRawFactorLabel u).2 = Fin.last (p+1) :=
      shuffleChosenFactorRank_last s (shuffleLeftStepPositions_card w) v hlast
    change shuffleRawBoundaryTerm X Y (shuffleXBoundaryGrade p q) a b (w,v) = _
    rw [hv]
    unfold shuffleXFactorTerm
    rw [hwt, hr]
    exact shuffleXFace_signedTerm_terminal X Y a b w hselected
  · have hv : v = d.castSucc := Fin.ext (shuffleChosenDeletionStep_nonlast_val v hlast).symm
    have hprev := shuffleChosenAt_nonlast_previous s v hc hlast
    have hr : (shuffleXRawFactorLabel u).2 = shuffleXFaceRank w d := by
      apply Fin.ext
      exact shuffleChosenFactorRank_nonlast_val s (shuffleLeftStepPositions_card w) v hlast
    change shuffleRawBoundaryTerm X Y (shuffleXBoundaryGrade p q) a b (w,v) = _
    rw [hv]
    unfold shuffleXFactorTerm
    rw [hword, hr]
    exact shuffleXFace_signedTerm_nonterminal X Y a b w d hd hprev

theorem shuffleYRawFactorTerm_reindex (X Y : TopCat.{0}) {p q : ℕ}
    (a : originalSimplex X p) (b : originalSimplex Y (q+1))
    (u : ShuffleYBoundaryLabel (shuffleYBoundaryGrade p q)) :
    shuffleRawBoundaryTerm X Y (shuffleYBoundaryGrade p q) a b u.val =
      shuffleYFactorTerm X Y a b (shuffleYRawFactorLabel u) := by
  let w := u.val.1
  let v := u.val.2
  let d := shuffleChosenDeletionStep v
  let s := shuffleYPositions (p := p) (q := q+1) w
  have hc : shuffleChosenAt s v := (shuffleYRawChosen_iff w v).mp u.property
  have hd : d ∉ w.val := (Finset.mem_sdiff.mp hc.2).2
  have hword : (shuffleYRawFactorLabel u).1 = eraseShuffleY w d hd := by
    apply Subtype.ext
    change Finset.univ \ eraseShuffleStepPositions d (Finset.univ \ w.val) =
      eraseShuffleStepPositions d w.val
    rw [eraseShuffleStepPositions_compl d w.val, shufflePositionCompl_compl]
  by_cases hlast : v.val = p+q+1
  · have hv : v = Fin.last (p+q+1) := Fin.ext hlast
    have hstep : d = Fin.last (p+q) := (shuffleChosenSteps_last v hlast).2
    have hselected := hstep ▸ hd
    have hwt : (shuffleYRawFactorLabel u).1 = eraseShuffleY w (Fin.last (p+q)) hselected :=
      hword.trans (eraseShuffleY_index_eq w hstep hd hselected)
    have hr : (shuffleYRawFactorLabel u).2 = Fin.last (q+1) :=
      shuffleChosenFactorRank_last s (shuffleYPositions_card (p := p) (q := q+1) w) v hlast
    change shuffleRawBoundaryTerm X Y (shuffleYBoundaryGrade p q) a b (w,v) = _
    rw [hv]
    unfold shuffleYFactorTerm
    rw [hwt, hr]
    exact shuffleYFace_signed_terminal X Y a b w hselected
  · have hv : v = d.castSucc := Fin.ext (shuffleChosenDeletionStep_nonlast_val v hlast).symm
    have hp := shuffleChosenAt_nonlast_previous s v hc hlast
    have hprev : d.val = 0 ∨ ∃ i : Fin (p+q+1), i.val+1 = d.val ∧ i ∉ w.val := by
      rcases hp with hz | ⟨i,he,hi⟩
      · exact Or.inl hz
      · exact Or.inr ⟨i,he,(Finset.mem_sdiff.mp hi).2⟩
    have hr : (shuffleYRawFactorLabel u).2 = shuffleYFaceRank w d hd := by
      apply Fin.ext
      exact shuffleChosenFactorRank_nonlast_val s (shuffleYPositions_card (p := p) (q := q+1) w) v hlast
    change shuffleRawBoundaryTerm X Y (shuffleYBoundaryGrade p q) a b (w,v) = _
    rw [hv]
    unfold shuffleYFactorTerm
    rw [hword, hr]
    exact shuffleYFace_signed_nonterminal X Y a b w d hd hprev

end KnotHolonomy.ContractRevision20261117.SourceForward0306.TE03.PureAW
