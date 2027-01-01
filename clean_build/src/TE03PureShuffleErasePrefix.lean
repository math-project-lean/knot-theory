import TE03PureShuffleEraseStep

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.TE03.PureAW

/-- Map a retained prefix to the corresponding literal old prefix
with its deleted position omitted, assuming the matching cutoffs. -/
theorem eraseShufflePrefixMap {n : ℕ} (d : Fin (n+1))
    (s : Finset (Fin (n+1))) (k K : ℕ)
    (hcut : ∀ i : Fin n, i.val < k ↔ (d.succAbove i).val < K) :
    ((eraseShuffleStepPositions d s).filter (fun i => i.val < k)).map
        (shuffleRetainedStepEmbedding d) =
      (s.filter (fun u => u.val < K)).erase d := by
  apply Finset.ext
  intro u
  constructor
  · intro hu
    rcases Finset.mem_map.mp hu with ⟨i, hi, hiu⟩
    change d.succAbove i = u at hiu
    subst u
    rcases Finset.mem_filter.mp hi with ⟨his, hik⟩
    exact Finset.mem_erase.mpr ⟨Fin.succAbove_ne d i, Finset.mem_filter.mpr
      ⟨(mem_eraseShuffleStepPositions d s i).mp his, (hcut i).mp hik⟩⟩
  · intro hu
    rcases Finset.mem_erase.mp hu with ⟨hud, hus⟩
    obtain ⟨i, hi⟩ : ∃ i : Fin n, d.succAbove i = u :=
      Fin.exists_succAbove_eq_iff.mpr hud
    subst u
    rcases Finset.mem_filter.mp hus with ⟨his, hik⟩
    exact Finset.mem_map.mpr ⟨i, Finset.mem_filter.mpr
      ⟨(mem_eraseShuffleStepPositions d s i).mpr his, (hcut i).mpr hik⟩, rfl⟩

theorem eraseShufflePrefix_card {n : ℕ} (d : Fin (n+1))
    (s : Finset (Fin (n+1))) (k K : ℕ)
    (hcut : ∀ i : Fin n, i.val < k ↔ (d.succAbove i).val < K) :
    shufflePrefixCount (eraseShuffleStepPositions d s) k =
       ((s.filter (fun u => u.val < K)).erase d).card := by
  unfold shufflePrefixCount
  rw [← eraseShufflePrefixMap d s k K hcut, Finset.card_map]

/-- Before the deleted position the cutoff is unchanged. -/
theorem eraseShufflePrefix_before {n : ℕ} (d : Fin (n+1))
    (s : Finset (Fin (n+1))) (k : ℕ) (hk : k ≤ d.val) :
    shufflePrefixCount (eraseShuffleStepPositions d s) k =
      shufflePrefixCount s k := by
  have hcut (i : Fin n) : i.val < k ↔ (d.succAbove i).val < k := by
    rw [skip_value]
    split_ifs <;> omega
  have hd : d ∉ s.filter (fun u => u.val < k) := by
    intro h
    exact (Nat.not_lt_of_ge hk) (Finset.mem_filter.mp h).2
  exact (eraseShufflePrefix_card d s k k hcut).trans
    (congrArg (fun t : Finset (Fin (n+1)) => t.card) (Finset.erase_eq_of_notMem hd))

/-- At or after the deleted position the old cutoff is one higher, and
the old count includes the deleted position exactly when selected. -/
theorem eraseShufflePrefix_after {n : ℕ} (d : Fin (n+1))
    (s : Finset (Fin (n+1))) (k : ℕ) (hk : d.val ≤ k) :
    shufflePrefixCount (eraseShuffleStepPositions d s) k + (if d ∈ s then 1 else 0) =
      shufflePrefixCount s (k+1) := by
  have hcut (i : Fin n) : i.val < k ↔ (d.succAbove i).val < k+1 := by
    rw [skip_value]
    split_ifs <;> omega
  have hp : (d ∈ s.filter (fun u => u.val < k+1)) ↔ d ∈ s := by
    rw [Finset.mem_filter]
    exact ⟨And.left, fun h => ⟨h, by omega⟩⟩
  rw [eraseShufflePrefix_card d s k (k+1) hcut]
  change ((s.filter (fun u => u.val < k+1)).erase d).card + (if d ∈ s then 1 else 0) =
    (s.filter (fun u => u.val < k+1)).card
  by_cases hd : d ∈ s
  · rw [if_pos hd, Finset.card_erase_of_mem (hp.mpr hd)]
    have ht := Finset.card_pos.mpr ⟨d, hp.mpr hd⟩
    omega
  · rw [if_neg hd, Finset.erase_eq_of_notMem (fun h => hd (hp.mp h)), Nat.add_zero]

/-- Complementing the old chosen steps and then retaining is exactly
the complement of the compressed steps, on the shorter actual index. -/
theorem eraseShuffleStepPositions_compl {n : ℕ} (d : Fin (n+1))
    (s : Finset (Fin (n+1))) :
    eraseShuffleStepPositions d (Finset.univ \ s) =
      Finset.univ \ eraseShuffleStepPositions d s := by
  apply Finset.ext
  intro i
  simp only [mem_eraseShuffleStepPositions, Finset.mem_sdiff, Finset.mem_univ, true_and]

end KnotHolonomy.ContractRevision20261117.SourceForward0306.TE03.PureAW
