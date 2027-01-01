import TE03PureShuffleEraseFaceCoordinates

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.TE03.PureAW

/-- The previous step, clamped to the first one at vertex zero. -/
def shuffleChosenPreviousStep {n : ℕ} (v : Fin (n + 2)) : Fin (n + 1) :=
  ⟨v.val - 1, by
    have hv := v.isLt
    omega⟩

/-- The following step to delete, clamped to the last one at the
terminal vertex. -/
def shuffleChosenDeletionStep {n : ℕ} (v : Fin (n + 2)) : Fin (n + 1) :=
  ⟨min v.val n, by
    have hv := min_le_right v.val n
    omega⟩

def shuffleChosenAt {n : ℕ} (s : Finset (Fin (n + 1))) (v : Fin (n + 2)) : Prop :=
  shuffleChosenPreviousStep v ∈ s ∧ shuffleChosenDeletionStep v ∈ s

theorem shuffleChosenPreviousStep_val {n : ℕ} (v : Fin (n + 2)) :
    (shuffleChosenPreviousStep v).val = v.val - 1 := rfl

theorem shuffleChosenDeletionStep_val {n : ℕ} (v : Fin (n + 2)) :
    (shuffleChosenDeletionStep v).val = min v.val n := rfl

theorem shuffleChosenSteps_first {n : ℕ} (v : Fin (n + 2)) (h : v.val = 0) :
    shuffleChosenPreviousStep v = ⟨0, Nat.zero_lt_succ n⟩ ∧
      shuffleChosenDeletionStep v = ⟨0, Nat.zero_lt_succ n⟩ := by
  constructor
  · apply Fin.ext
    change v.val - 1 = 0
    omega
  · apply Fin.ext
    change min v.val n = 0
    rw [h, min_eq_left (Nat.zero_le n)]

theorem shuffleChosenSteps_last {n : ℕ} (v : Fin (n + 2)) (h : v.val = n + 1) :
    shuffleChosenPreviousStep v = Fin.last n ∧ shuffleChosenDeletionStep v = Fin.last n := by
  constructor
  · apply Fin.ext
    change v.val - 1 = n
    omega
  · apply Fin.ext
    change min v.val n = n
    exact min_eq_right (by omega)

theorem shuffleChosenDeletionStep_nonlast_val {n : ℕ} (v : Fin (n + 2))
    (h : v.val ≠ n + 1) :
    (shuffleChosenDeletionStep v).val = v.val := by
  change min v.val n = v.val
  have hv := v.isLt
  exact min_eq_left (by omega)

theorem shuffleChosenAt_selected {n : ℕ} (s : Finset (Fin (n + 1))) (v : Fin (n + 2))
    (h : shuffleChosenAt s v) : shuffleChosenDeletionStep v ∈ s :=
  h.2

theorem shuffleChosenAt_previous {n : ℕ} (s : Finset (Fin (n + 1))) (v : Fin (n + 2))
    (h : shuffleChosenAt s v) : shuffleChosenPreviousStep v ∈ s :=
  h.1

theorem shuffleChosenAt_nonlast_previous {n : ℕ}
    (s : Finset (Fin (n + 1))) (v : Fin (n + 2)) (h : shuffleChosenAt s v)
    (hn : v.val ≠ n + 1) :
    (shuffleChosenDeletionStep v).val = 0 ∨
      ∃ i : Fin (n + 1), i.val + 1 = (shuffleChosenDeletionStep v).val ∧ i ∈ s := by
  have hval := shuffleChosenDeletionStep_nonlast_val v hn
  by_cases hz : v.val = 0
  · exact Or.inl (hval.trans hz)
  · refine Or.inr ⟨shuffleChosenPreviousStep v, ?_, h.1⟩
    rw [shuffleChosenPreviousStep_val, hval]
    omega

private theorem chosenPrefix_le_card {n : ℕ} (s : Finset (Fin n)) (a : ℕ) :
    shufflePrefixCount s a ≤ s.card :=
  Finset.card_le_card (Finset.filter_subset _ _)

private theorem chosenPrefix_full {n : ℕ} (s : Finset (Fin n)) :
    shufflePrefixCount s n = s.card := by
  change (s.filter (fun i => i.val < n)).card = s.card
  apply congrArg Finset.card
  apply Finset.ext
  intro i
  simp only [Finset.mem_filter]
  exact ⟨And.left, fun hi => ⟨hi, i.isLt⟩⟩

/-- The factor vertex removed when this same-color boundary label is
erased. The terminal vertex is special: omit the old factor's last
vertex, not the prefix immediately before the deleted step. -/
def shuffleChosenFactorRank {n r : ℕ} (s : Finset (Fin (n + 1))) (hc : s.card = r + 1)
    (v : Fin (n + 2)) : Fin (r + 2) :=
  ⟨if v.val = n + 1 then r + 1 else shufflePrefixCount s (shuffleChosenDeletionStep v).val, by
    split_ifs
    · omega
    · have hb := chosenPrefix_le_card s (shuffleChosenDeletionStep v).val
      omega⟩

theorem shuffleChosenFactorRank_last {n r : ℕ} (s : Finset (Fin (n + 1)))
    (hc : s.card = r + 1) (v : Fin (n + 2)) (h : v.val = n + 1) :
    shuffleChosenFactorRank s hc v = Fin.last (r + 1) := by
  apply Fin.ext
  change (if v.val = n + 1 then r + 1 else shufflePrefixCount s (shuffleChosenDeletionStep v).val) =
    r + 1
  rw [ite_eq_left h]

theorem shuffleChosenFactorRank_nonlast_val {n r : ℕ} (s : Finset (Fin (n + 1)))
    (hc : s.card = r + 1) (v : Fin (n + 2)) (h : v.val ≠ n + 1) :
    (shuffleChosenFactorRank s hc v).val =
      shufflePrefixCount s (shuffleChosenDeletionStep v).val := by
  change (if v.val = n+1 then r+1 else shufflePrefixCount s (shuffleChosenDeletionStep v).val) =
    shufflePrefixCount s (shuffleChosenDeletionStep v).val
  exact ite_eq_right h

theorem shuffleChosenFactorRank_first_val {n r : ℕ} (s : Finset (Fin (n + 1)))
    (hc : s.card = r + 1) (v : Fin (n + 2)) (h : v.val = 0) :
    (shuffleChosenFactorRank s hc v).val = 0 := by
  have hn : v.val ≠ n + 1 := by omega
  rw [shuffleChosenFactorRank_nonlast_val s hc v hn, shuffleChosenDeletionStep_nonlast_val v hn, h]
  simp [shufflePrefixCount]

theorem shuffleChosenFactorRank_nonlast_le {n r : ℕ} (s : Finset (Fin (n + 1)))
    (hc : s.card = r + 1) (v : Fin (n + 2)) (hs : shuffleChosenAt s v)
    (hn : v.val ≠ n + 1) :
    (shuffleChosenFactorRank s hc v).val ≤ r := by
  rw [shuffleChosenFactorRank_nonlast_val s hc v hn]
  let d := shuffleChosenDeletionStep v
  have hb := shuffleErase_prefix_strict s (Nat.le_of_lt d.isLt) d
    (shuffleChosenAt_selected s v hs) (Nat.le_refl _) d.isLt
  have hcap : shufflePrefixCount s (n+1) = r+1 := (chosenPrefix_full (n := n+1) s).trans hc
  rw [hcap] at hb
  exact Nat.le_of_lt_succ hb

theorem shuffleChosenFactorRank_eq_last_iff {n r : ℕ} (s : Finset (Fin (n + 1)))
    (hc : s.card = r + 1) (v : Fin (n + 2)) (hs : shuffleChosenAt s v) :
    shuffleChosenFactorRank s hc v = Fin.last (r + 1) ↔ v.val = n + 1 := by
  constructor
  · intro hr
    by_contra hn
    have hb := shuffleChosenFactorRank_nonlast_le s hc v hs hn
    rw [hr] at hb
    change r + 1 ≤ r at hb
    omega
  · exact shuffleChosenFactorRank_last s hc v

abbrev ShuffleChosenFaceSource (n r : ℕ) :=
  {u : {s : Finset (Fin (n + 1)) // s.card = r + 1} × Fin (n + 2) //
    shuffleChosenAt u.1.val u.2}

abbrev ShuffleChosenFaceTarget (n r : ℕ) :=
  {s : Finset (Fin n) // s.card = r} × Fin (r + 2)

/-- The forward selected-color label sends the original chosen support
to its actual erasure, and records the literal omitted factor vertex. -/
def shuffleChosenFaceForward {n r : ℕ} (u : ShuffleChosenFaceSource n r) :
    ShuffleChosenFaceTarget n r :=
  (⟨eraseShuffleStepPositions (shuffleChosenDeletionStep u.val.2) u.val.1.val, by
      exact (eraseShuffleStepPositions_card_of_mem _ _ u.property.2).trans
        ((congrArg (fun c : ℕ => c-1) u.val.1.property).trans (by omega))⟩,
    shuffleChosenFactorRank u.val.1.val u.val.1.property u.val.2)

theorem shuffleChosenFaceForward_positions_map {n r : ℕ} (u : ShuffleChosenFaceSource n r) :
    ((shuffleChosenFaceForward u).1.val).map
      (shuffleRetainedStepEmbedding (shuffleChosenDeletionStep u.val.2)) =
      u.val.1.val.erase (shuffleChosenDeletionStep u.val.2) :=
  eraseShuffleStepPositions_map (shuffleChosenDeletionStep u.val.2) u.val.1.val

theorem shuffleChosenFaceForward_nonlast_prefix {n r : ℕ} (u : ShuffleChosenFaceSource n r)
    (hn : u.val.2.val ≠ n + 1) :
    (shuffleChosenFaceForward u).2.val =
      shufflePrefixCount (shuffleChosenFaceForward u).1.val
        (shuffleChosenDeletionStep u.val.2).val := by
  change (shuffleChosenFactorRank u.val.1.val u.val.1.property u.val.2).val =
    shufflePrefixCount (eraseShuffleStepPositions (shuffleChosenDeletionStep u.val.2) u.val.1.val)
      (shuffleChosenDeletionStep u.val.2).val
  rw [shuffleChosenFactorRank_nonlast_val u.val.1.val u.val.1.property u.val.2 hn]
  exact (eraseShufflePrefix_before _ _ _ (Nat.le_refl _)).symm

#print axioms shuffleChosenFactorRank_eq_last_iff
#print axioms shuffleChosenFaceForward
#print axioms shuffleChosenFaceForward_positions_map
end KnotHolonomy.ContractRevision20261117.SourceForward0306.TE03.PureAW
