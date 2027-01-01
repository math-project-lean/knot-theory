import TE03PureShuffleAdjacentSwap

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open scoped BigOperators

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.TE03.PureAW

/-- Passing an occupied position increases the selected-kind prefix count
by exactly one. This uses the same strict cutoff as the staircase maps. -/
theorem prefixCount_at_next_step {n : ℕ} (s : Finset (Fin n))
    {i j : Fin n} (adj : j.val = i.val+1) (hi : i ∈ s) :
    shufflePrefixCount s j.val = shufflePrefixCount s i.val + 1 := by
  have hfilter : (s.filter (fun u => u.val < j.val)) =
      insert i (s.filter (fun u => u.val < i.val)) := by
    apply Finset.ext
    intro u
    simp only [Finset.mem_filter, Finset.mem_insert]
    constructor
    · rintro ⟨hus, huj⟩
      by_cases hui : u.val = i.val
      · exact Or.inl (Fin.ext hui)
      · exact Or.inr ⟨hus, by omega⟩
    · rintro (rfl | ⟨hus, hui⟩)
      · exact ⟨hi, by omega⟩
      · exact ⟨hus, by omega⟩
  have hnot : i ∉ s.filter (fun u => u.val < i.val) := by
    intro h
    exact (Nat.lt_irrefl _) (Finset.mem_filter.mp h).2
  unfold shufflePrefixCount
  rw [hfilter, Finset.card_insert_of_notMem hnot]

/-- A literal adjacent XY-to-YX swap adds exactly one Y-before-X
inversion, with all other X-prefix contributions unchanged. -/
theorem shuffleInversions_adjacent_xy {p q : ℕ} (i j : Fin (p+q))
    (w : ShuffleWord p q) (adj : j.val = i.val+1)
    (hi : i ∈ w.val) (hj : j ∉ w.val) :
    shuffleInversions (shuffleSwap i j w) = shuffleInversions w + 1 := by
  let f : Fin (p+q) → ℕ := fun u =>
    shufflePrefixCount (shuffleYPositions (shuffleSwap i j w)) (Equiv.swap i j u).val
  let g : Fin (p+q) → ℕ := fun u =>
    shufflePrefixCount (shuffleYPositions w) u.val
  have hiY : i ∈ shuffleYPositions (shuffleSwap i j w) := by
    simp only [shuffleYPositions, Finset.mem_sdiff, Finset.mem_univ, true_and,
      shuffleSwap_x_mem, Equiv.swap_apply_left, hj, not_false_eq_true]
  have hspecial : f i = g i + 1 := by
    change shufflePrefixCount (shuffleYPositions (shuffleSwap i j w))
        (Equiv.swap i j i).val =
      shufflePrefixCount (shuffleYPositions w) i.val + 1
    rw [Equiv.swap_apply_left, prefixCount_at_next_step _ adj hiY,
      shuffleSwap_prefix_y_eq i j w adj i.val (by omega)]
  have hrest : (∑ u ∈ w.val.erase i, f u) = ∑ u ∈ w.val.erase i, g u := by
    apply Finset.sum_congr rfl
    intro u hu
    rcases Finset.mem_erase.mp hu with ⟨hui, huw⟩
    have huj : u ≠ j := fun h => hj (h ▸ huw)
    have hc : u.val ≠ i.val+1 := by
      intro h
      exact huj (Fin.ext (h.trans adj.symm))
    change shufflePrefixCount (shuffleYPositions (shuffleSwap i j w))
        (Equiv.swap i j u).val =
      shufflePrefixCount (shuffleYPositions w) u.val
    rw [Equiv.swap_apply_of_ne_of_ne hui huj, shuffleSwap_prefix_y_eq i j w adj u.val hc]
  change shuffleInversions (shuffleSwap i j w) = (∑ u ∈ w.val, g u) + 1
  calc
    shuffleInversions (shuffleSwap i j w) = ∑ u ∈ w.val, f u := by
      change (∑ u ∈ w.val.map (Equiv.swap i j).toEmbedding,
          shufflePrefixCount (shuffleYPositions (shuffleSwap i j w)) u.val) = _
      rw [Finset.sum_map]
      rfl
    _ = (∑ u ∈ w.val.erase i, f u) + f i := (Finset.sum_erase_add _ _ hi).symm
    _ = (∑ u ∈ w.val, g u) + 1 := by
      rw [hrest, hspecial, ← Nat.add_assoc, Finset.sum_erase_add _ _ hi]

theorem shuffleSign_adjacent_xy {p q : ℕ} (i j : Fin (p+q))
    (w : ShuffleWord p q) (adj : j.val = i.val+1)
    (hi : i ∈ w.val) (hj : j ∉ w.val) :
    shuffleSign (shuffleSwap i j w) = -shuffleSign w := by
  unfold shuffleSign
  rw [shuffleInversions_adjacent_xy i j w adj hi hj, pow_succ, mul_neg_one]

/-- Opposite coefficients for both orientations of distinct adjacent
steps. The reverse orientation follows from the literal swap involution. -/
theorem shuffleSign_adjacent_unlike {p q : ℕ} (i j : Fin (p+q))
    (w : ShuffleWord p q) (adj : j.val = i.val+1)
    (h : (i ∈ w.val ∧ j ∉ w.val) ∨ (i ∉ w.val ∧ j ∈ w.val)) :
    shuffleSign (shuffleSwap i j w) = -shuffleSign w := by
  rcases h with ⟨hi, hj⟩ | ⟨hi, hj⟩
  · exact shuffleSign_adjacent_xy i j w adj hi hj
  · have hsi : i ∈ (shuffleSwap i j w).val := by
      rw [shuffleSwap_x_mem, Equiv.swap_apply_left]
      exact hj
    have hsj : j ∉ (shuffleSwap i j w).val := by
      rw [shuffleSwap_x_mem, Equiv.swap_apply_right]
      exact hi
    have hs := shuffleSign_adjacent_xy i j (shuffleSwap i j w) adj hsi hsj
    rw [shuffleSwap_involutive i j w] at hs
    calc
      shuffleSign (shuffleSwap i j w) = -(-shuffleSign (shuffleSwap i j w)) :=
        (neg_neg _).symm
      _ = -shuffleSign w := congrArg (fun z : ℤ => -z) hs.symm

end KnotHolonomy.ContractRevision20261117.SourceForward0306.TE03.PureAW
