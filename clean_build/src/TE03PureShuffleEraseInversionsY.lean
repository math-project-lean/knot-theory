import TE03PureShuffleEraseInversionsX

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open scoped BigOperators

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.TE03.PureAW

/-- A retained X counts the erased Y in the original prefix if and
only if its old position is strictly after the erased step. -/
theorem eraseY_retained_prefix (n : ℕ) (d : Fin (n+1))
    (s : Finset (Fin (n+1))) (hd : d ∉ s) (t : Fin n) :
    shufflePrefixCount (Finset.univ \ s) (d.succAbove t).val =
      shufflePrefixCount (Finset.univ \ eraseShuffleStepPositions d s) t.val +
        (if d.val < (d.succAbove t).val then 1 else 0) := by
  have hcut : d.val ≤ t.val ↔ d.val < (d.succAbove t).val := by
    rw [skip_value]
    split_ifs <;> omega
  have h := eraseShuffleStepYPrefix_at_retained d s t
  by_cases hle : d.val ≤ t.val
  · rw [ite_eq_left (show d ∉ s ∧ d.val ≤ t.val from ⟨hd, hle⟩)] at h
    rw [ite_eq_left (hcut.mp hle)]
    exact h.symm
  · have hnot : ¬ (d ∉ s ∧ d.val ≤ t.val) := fun hu => hle hu.2
    rw [ite_eq_right hnot] at h
    rw [ite_eq_right (show ¬ d.val < (d.succAbove t).val from fun hu => hle (hcut.mpr hu))]
    exact h.symm

/-- Exact inversion difference on the literal finite word supports.
The extra cardinal counts old X steps strictly after the deleted Y. -/
theorem eraseY_positions_inversions (n : ℕ) (d : Fin (n+1))
    (s : Finset (Fin (n+1))) (hd : d ∉ s) :
    (∑ u ∈ s, shufflePrefixCount (Finset.univ \ s) u.val) =
      (∑ t ∈ eraseShuffleStepPositions d s,
        shufflePrefixCount (Finset.univ \ eraseShuffleStepPositions d s) t.val) +
      (s.filter (fun u => d.val < u.val)).card := by
  let T := eraseShuffleStepPositions d s
  let emb := shuffleRetainedStepEmbedding d
  have hmap : T.map emb = s :=
    (eraseShuffleStepPositions_map d s).trans (Finset.erase_eq_of_notMem hd)
  let f : Fin (n+1) → ℕ := fun u => shufflePrefixCount (Finset.univ \ s) u.val
  let g : Fin n → ℕ := fun t => shufflePrefixCount (Finset.univ \ T) t.val
  let h : Fin (n+1) → ℕ := fun u => if d.val < u.val then 1 else 0
  have hsum (l : Fin (n+1) → ℕ) : (∑ u ∈ s, l u) = ∑ t ∈ T, l (emb t) := by
    rw [← hmap, Finset.sum_map]
  have hlabel (t : Fin n) : f (emb t) = g t + h (emb t) :=
    eraseY_retained_prefix n d s hd t
  have hcard : (∑ u ∈ s, h u) = (s.filter (fun u => d.val < u.val)).card := by
    change (∑ u ∈ s, if d.val < u.val then (1 : ℕ) else 0) = _
    rw [← Finset.sum_filter]
    simp
  change (∑ u ∈ s, f u) = (∑ t ∈ T, g t) + _
  calc
    (∑ u ∈ s, f u) = ∑ t ∈ T, f (emb t) := hsum f
    _ = ∑ t ∈ T, (g t + h (emb t)) := Finset.sum_congr rfl (fun t _ => hlabel t)
    _ = (∑ t ∈ T, g t) + ∑ t ∈ T, h (emb t) := Finset.sum_add_distrib
    _ = _ := congrArg (fun N : ℕ => (∑ t ∈ T, g t) + N) ((hsum h).symm.trans hcard)

/-- Delete a Y from an actual shuffle word, preserving its literal
position representation and reducing the inversion count by exactly
its number of following X steps. -/
theorem eraseShuffleY_inversions {p q : ℕ} (w : ShuffleWord p (q+1))
    (d : Fin (p+q+1)) (hd : d ∉ w.val) :
    shuffleInversions w = shuffleInversions (eraseShuffleY w d hd) +
      (w.val.filter (fun u => d.val < u.val)).card :=
  eraseY_positions_inversions (p+q) d w.val hd

end KnotHolonomy.ContractRevision20261117.SourceForward0306.TE03.PureAW
