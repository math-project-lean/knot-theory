import TE03PureShuffleBoundaryPartition
import TE03PureShuffleChosenFaceForward
import TE03PureShuffleXFaceSelectors

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.TE03.PureAW

theorem shuffleYBoundaryGrade (p q : ℕ) : p+(q+1) = p+q+1 := rfl

/-- Arithmetic reindexing of literal finite sets only. -/
def shufflePositionSetCast {m n : ℕ} (e : m=n) (s : Finset (Fin m)) : Finset (Fin n) :=
  cast (congrArg (fun k => Finset (Fin k)) e) s

theorem shufflePositionSetCast_card {m n : ℕ} (e : m=n) (s : Finset (Fin m)) :
    (shufflePositionSetCast e s).card = s.card := by
  subst n
  rfl

theorem shufflePositionSetCast_back {m n : ℕ} (e : m=n) (s : Finset (Fin m)) :
    shufflePositionSetCast e.symm (shufflePositionSetCast e s) = s := by
  subst n
  rfl

theorem shufflePositionSetCast_mem {m n : ℕ} (e : m=n) (s : Finset (Fin m)) (i : Fin m) :
    (i.cast e) ∈ shufflePositionSetCast e s ↔ i ∈ s := by
  subst n
  rfl

theorem shuffleRawBefore_cast_eq {p q n : ℕ} (e : p+q=n+1) (v : Fin (n+2)) :
    (shuffleRawBoundaryBefore e v).cast e = shuffleChosenPreviousStep v := by
  apply Fin.ext
  rfl

theorem shuffleRawAfter_cast_eq {p q n : ℕ} (e : p+q=n+1) (v : Fin (n+2)) :
    (shuffleRawBoundaryAfter e v).cast e = shuffleChosenDeletionStep v := by
  apply Fin.ext
  rfl

theorem shuffleXRawChosen_iff {p q : ℕ} (w : ShuffleWord (p+1) q) (v : Fin (p+q+2)) :
    shuffleRawBoundaryX (shuffleXBoundaryGrade p q) (w,v) ↔
      shuffleChosenAt (shuffleLeftStepPositions w) v := by
  let e := shuffleXBoundaryGrade p q
  change (shuffleRawBoundaryBefore e v ∈ w.val ∧ shuffleRawBoundaryAfter e v ∈ w.val) ↔
    (shuffleChosenPreviousStep v ∈ shufflePositionSetCast e w.val ∧
      shuffleChosenDeletionStep v ∈ shufflePositionSetCast e w.val)
  rw [← shuffleRawBefore_cast_eq e v, ← shuffleRawAfter_cast_eq e v]
  exact and_congr (shufflePositionSetCast_mem e w.val (shuffleRawBoundaryBefore e v)).symm
    (shufflePositionSetCast_mem e w.val (shuffleRawBoundaryAfter e v)).symm

theorem shuffleYRawChosen_iff {p q : ℕ} (w : ShuffleWord p (q+1)) (v : Fin (p+q+2)) :
    shuffleRawBoundaryY (shuffleYBoundaryGrade p q) (w,v) ↔
      shuffleChosenAt (shuffleYPositions (p := p) (q := q+1) w) v := by
  let e := shuffleYBoundaryGrade p q
  change (shuffleRawBoundaryBefore e v ∉ w.val ∧ shuffleRawBoundaryAfter e v ∉ w.val) ↔
    (shuffleChosenPreviousStep v ∈ (Finset.univ \ w.val) ∧
      shuffleChosenDeletionStep v ∈ (Finset.univ \ w.val))
  have hprev : shuffleRawBoundaryBefore e v = shuffleChosenPreviousStep v := by
    apply Fin.ext
    rfl
  have hstep : shuffleRawBoundaryAfter e v = shuffleChosenDeletionStep v := by
    apply Fin.ext
    rfl
  rw [← hprev, ← hstep]
  simp only [Finset.mem_sdiff, Finset.mem_univ, true_and]

theorem shufflePositionCompl_compl {n : ℕ} (s : Finset (Fin n)) :
    Finset.univ \ (Finset.univ \ s) = s := by
  apply Finset.ext
  intro i
  simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, not_not]

theorem shufflePositionCompl_card {n a b : ℕ} (s : Finset (Fin n))
    (hs : s.card = a) (h : a+b=n) :
    (Finset.univ \ s).card = b := by
  have hh := Finset.card_sdiff_add_card_eq_card
    (show s ⊆ (Finset.univ : Finset (Fin n)) from Finset.subset_univ _)
  rw [hs, Finset.card_univ, Fintype.card_fin] at hh
  omega

def shuffleXRawToChosen {p q : ℕ} (u : ShuffleXBoundaryLabel (shuffleXBoundaryGrade p q)) :
    ShuffleChosenFaceSource (p+q) p :=
  ⟨(⟨shuffleLeftStepPositions u.val.1, shuffleLeftStepPositions_card u.val.1⟩, u.val.2),
    (shuffleXRawChosen_iff u.val.1 u.val.2).mp u.property⟩

def shuffleXChosenToRaw {p q : ℕ} (u : ShuffleChosenFaceSource (p+q) p) :
    ShuffleXBoundaryLabel (shuffleXBoundaryGrade p q) := by
  let e := shuffleXBoundaryGrade p q
  let s := shufflePositionSetCast e.symm u.val.1.val
  let w : ShuffleWord (p+1) q := ⟨s,
    (shufflePositionSetCast_card e.symm u.val.1.val).trans u.val.1.property⟩
  have hset : shuffleLeftStepPositions w = u.val.1.val :=
    shufflePositionSetCast_back e.symm u.val.1.val
  exact ⟨(w,u.val.2),(shuffleXRawChosen_iff w u.val.2).mpr (hset.symm ▸ u.property)⟩

def shuffleXRawChosenEquiv (p q : ℕ) :
    ShuffleXBoundaryLabel (shuffleXBoundaryGrade p q) ≃ ShuffleChosenFaceSource (p+q) p where
  toFun := shuffleXRawToChosen
  invFun := shuffleXChosenToRaw
  left_inv u := by
    apply Subtype.ext
    apply Prod.ext
    · apply Subtype.ext
      exact shufflePositionSetCast_back (shuffleXBoundaryGrade p q) u.val.1.val
    · rfl
  right_inv u := by
    apply Subtype.ext
    apply Prod.ext
    · apply Subtype.ext
      exact shufflePositionSetCast_back (shuffleXBoundaryGrade p q).symm u.val.1.val
    · rfl

def shuffleYRawToChosen {p q : ℕ} (u : ShuffleYBoundaryLabel (shuffleYBoundaryGrade p q)) :
    ShuffleChosenFaceSource (p+q) q :=
  ⟨(⟨shuffleYPositions (p := p) (q := q+1) u.val.1,
        shuffleYPositions_card (p := p) (q := q+1) u.val.1⟩, u.val.2),
    (shuffleYRawChosen_iff u.val.1 u.val.2).mp u.property⟩

def shuffleYChosenToRaw {p q : ℕ} (u : ShuffleChosenFaceSource (p+q) q) :
    ShuffleYBoundaryLabel (shuffleYBoundaryGrade p q) := by
  let w : ShuffleWord p (q+1) :=
    ⟨Finset.univ \ u.val.1.val, shufflePositionCompl_card u.val.1.val u.val.1.property (by omega)⟩
  have hset : shuffleYPositions (p := p) (q := q+1) w = u.val.1.val :=
    shufflePositionCompl_compl u.val.1.val
  exact ⟨(w,u.val.2),(shuffleYRawChosen_iff w u.val.2).mpr (hset.symm ▸ u.property)⟩

def shuffleYRawChosenEquiv (p q : ℕ) :
    ShuffleYBoundaryLabel (shuffleYBoundaryGrade p q) ≃ ShuffleChosenFaceSource (p+q) q where
  toFun := shuffleYRawToChosen
  invFun := shuffleYChosenToRaw
  left_inv u := by
    apply Subtype.ext
    apply Prod.ext
    · apply Subtype.ext
      exact shufflePositionCompl_compl u.val.1.val
    · rfl
  right_inv u := by
    apply Subtype.ext
    apply Prod.ext
    · apply Subtype.ext
      exact shufflePositionCompl_compl u.val.1.val
    · rfl

/-- X is the shorter word's literal selected support. -/
def shuffleChosenXTargetEquiv (p q : ℕ) :
    ShuffleChosenFaceTarget (p+q) p ≃ ShuffleWord p q × Fin (p+2) :=
  Equiv.refl _

/-- Y is the exact complement of the shorter word's selected X support. -/
def shuffleChosenYTargetEquiv (p q : ℕ) :
    ShuffleChosenFaceTarget (p+q) q ≃ ShuffleWord p q × Fin (q+2) where
  toFun u := (⟨Finset.univ \ u.1.val,
    shufflePositionCompl_card u.1.val u.1.property (Nat.add_comm q p)⟩,u.2)
  invFun u := (⟨shuffleYPositions (p := p) (q := q) u.1,
      shuffleYPositions_card (p := p) (q := q) u.1⟩,u.2)
  left_inv u := by
    apply Prod.ext
    · apply Subtype.ext
      exact shufflePositionCompl_compl u.1.val
    · rfl
  right_inv u := by
    apply Prod.ext
    · apply Subtype.ext
      exact shufflePositionCompl_compl u.1.val
    · rfl

end KnotHolonomy.ContractRevision20261117.SourceForward0306.TE03.PureAW
