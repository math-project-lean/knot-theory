import TE03PureShuffleErasePrefix

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.TE03.PureAW

theorem shuffleErase_prefix_monotone {n : ℕ} (s : Finset (Fin n)) :
    Monotone (shufflePrefixCount s) := by
  intro a b hab
  apply Finset.card_le_card
  intro i hi
  rcases Finset.mem_filter.mp hi with ⟨his, hia⟩
  exact Finset.mem_filter.mpr ⟨his, lt_of_lt_of_le hia hab⟩

/-- A chosen step in the region between cutoffs forces strict growth. -/
theorem shuffleErase_prefix_strict {n : ℕ} (s : Finset (Fin n))
    {a b : ℕ} (hab : a ≤ b) (i : Fin n) (hi : i ∈ s)
    (ha : a ≤ i.val) (hb : i.val < b) :
    shufflePrefixCount s a < shufflePrefixCount s b := by
  apply Finset.card_lt_card
  apply Finset.ssubset_iff_subset_ne.mpr
  constructor
  · intro j hj
    rcases Finset.mem_filter.mp hj with ⟨hjs, hja⟩
    exact Finset.mem_filter.mpr ⟨hjs, lt_of_lt_of_le hja hab⟩
  · intro h
    have hib : i ∈ s.filter (fun j => j.val < b) := Finset.mem_filter.mpr ⟨hi, hb⟩
    have hia : i ∈ s.filter (fun j => j.val < a) := by
      rw [h]
      exact hib
    exact (Nat.not_lt_of_le ha) (Finset.mem_filter.mp hia).2

/-- For an unchosen letter, a retained face vertex has the same
coordinate in the shortened word. -/
theorem eraseUnchosenPrefix_delta {n : ℕ} (d : Fin (n+1))
    (s : Finset (Fin (n+1))) (hd : d ∉ s) (k : ℕ) :
    shufflePrefixCount s (if k < d.val then k else k+1) =
      shufflePrefixCount (eraseShuffleStepPositions d s) k := by
  by_cases hk : k < d.val
  · rw [ite_eq_left hk]
    exact (eraseShufflePrefix_before d s k (Nat.le_of_lt hk)).symm
  · rw [ite_eq_right hk]
    have h := eraseShufflePrefix_after d s k (Nat.le_of_not_gt hk)
    rw [ite_eq_right hd, Nat.add_zero] at h
    exact h.symm

/-- For the chosen letter at the first step or after an equal step,
the retained original vertices match the chosen factor face exactly.
The conditional is the literal scalar skip rule in that factor. -/
theorem eraseChosenPrefix_delta {n : ℕ} (d : Fin (n+1))
    (s : Finset (Fin (n+1))) (hd : d ∈ s)
    (hprev : d.val = 0 ∨ ∃ i : Fin (n+1), i.val + 1 = d.val ∧ i ∈ s)
    (k : ℕ) :
    shufflePrefixCount s (if k < d.val then k else k+1) =
      if shufflePrefixCount (eraseShuffleStepPositions d s) k < shufflePrefixCount s d.val then
        shufflePrefixCount (eraseShuffleStepPositions d s) k
      else shufflePrefixCount (eraseShuffleStepPositions d s) k + 1 := by
  by_cases hk : k < d.val
  · have hbefore := eraseShufflePrefix_before d s k (Nat.le_of_lt hk)
    have hlt : shufflePrefixCount (eraseShuffleStepPositions d s) k < shufflePrefixCount s d.val := by
      rw [hbefore]
      rcases hprev with hz | ⟨i, hid, his⟩
      · omega
      · exact shuffleErase_prefix_strict s (Nat.le_of_lt hk) i his (by omega) (by omega)
    rw [ite_eq_left hk, ite_eq_left hlt]
    exact hbefore.symm
  · have hle : d.val ≤ k := Nat.le_of_not_gt hk
    have hbase := eraseShufflePrefix_before d s d.val (Nat.le_refl _)
    have hr : ¬ shufflePrefixCount (eraseShuffleStepPositions d s) k < shufflePrefixCount s d.val := by
      refine Nat.not_lt_of_le ?_
      exact hbase.symm.trans_le (shuffleErase_prefix_monotone (eraseShuffleStepPositions d s) hle)
    rw [ite_eq_right hk, ite_eq_right hr]
    have hafter := eraseShufflePrefix_after d s k hle
    rw [ite_eq_left hd] at hafter
    exact hafter.symm

end KnotHolonomy.ContractRevision20261117.SourceForward0306.TE03.PureAW
