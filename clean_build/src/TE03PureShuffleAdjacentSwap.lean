import TE03PureShuffleStaircase
import Mathlib.Logic.Equiv.Basic

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.TE03.PureAW

/-- Swap two actual positions of a shuffle word, without changing which
finite set convention represents the word or changing its cardinality. -/
def shuffleSwap {p q : ℕ} (i j : Fin (p + q)) (w : ShuffleWord p q) : ShuffleWord p q :=
  ⟨w.val.map (Equiv.swap i j).toEmbedding, by rw [Finset.card_map, w.property]⟩

theorem swapPosition_twice {n : ℕ} (i j u : Fin n) :
    Equiv.swap i j (Equiv.swap i j u) = u := by
  by_cases hi : u = i
  · subst u
    rw [Equiv.swap_apply_left, Equiv.swap_apply_right]
  · by_cases hj : u = j
    · subst u
      rw [Equiv.swap_apply_right, Equiv.swap_apply_left]
    · simp only [Equiv.swap_apply_of_ne_of_ne hi hj]

private theorem mem_swapPositionMap {n : ℕ} (i j : Fin n)
    (s : Finset (Fin n)) (u : Fin n) :
    u ∈ s.map (Equiv.swap i j).toEmbedding ↔ Equiv.swap i j u ∈ s := by
  constructor
  · intro hu
    rcases Finset.mem_map.mp hu with ⟨v, hv, hvu⟩
    change Equiv.swap i j v = u at hvu
    rw [← hvu, swapPosition_twice]
    exact hv
  · intro hu
    exact Finset.mem_map.mpr ⟨Equiv.swap i j u, hu, swapPosition_twice i j u⟩

theorem shuffleSwap_x_mem {p q : ℕ} (i j : Fin (p + q)) (w : ShuffleWord p q)
    (u : Fin (p + q)) :
    u ∈ (shuffleSwap i j w).val ↔ Equiv.swap i j u ∈ w.val :=
  mem_swapPositionMap i j w.val u

theorem shuffleSwap_involutive {p q : ℕ} (i j : Fin (p + q)) :
    Function.Involutive (shuffleSwap i j : ShuffleWord p q → ShuffleWord p q) := by
  intro w
  apply Subtype.ext
  apply Finset.ext
  intro u
  change u ∈ (w.val.map (Equiv.swap i j).toEmbedding).map (Equiv.swap i j).toEmbedding ↔
    u ∈ w.val
  simp only [mem_swapPositionMap, swapPosition_twice]

/-- The complement representing Y positions is transported by the same
actual position permutation. -/
theorem shuffleSwap_y_positions {p q : ℕ} (i j : Fin (p + q)) (w : ShuffleWord p q) :
    shuffleYPositions (shuffleSwap i j w) =
      (shuffleYPositions w).map (Equiv.swap i j).toEmbedding := by
  apply Finset.ext
  intro u
  change u ∈ (Finset.univ \ w.val.map (Equiv.swap i j).toEmbedding) ↔
    u ∈ (Finset.univ \ w.val).map (Equiv.swap i j).toEmbedding
  simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, mem_swapPositionMap]

/-- At every cutoff other than the one between the two adjacent steps,
swapping positions preserves membership in the prefix. Adjacency already
implies that the two positions are distinct. -/
theorem shuffleSwap_cutoff_iff {n : ℕ} (i j : Fin n)
    (adj : j.val = i.val + 1) (k : ℕ) (hk : k ≠ i.val + 1) (u : Fin n) :
    (Equiv.swap i j u).val < k ↔ u.val < k := by
  by_cases hi : u = i
  · subst u
    rw [Equiv.swap_apply_left]
    omega
  · by_cases hj : u = j
    · subst u
      rw [Equiv.swap_apply_right]
      omega
    · rw [Equiv.swap_apply_of_ne_of_ne hi hj]

theorem swapPositionMap_filter {n : ℕ} (i j : Fin n)
    (s : Finset (Fin n)) (adj : j.val = i.val + 1) (k : ℕ) (hk : k ≠ i.val + 1) :
    ((s.map (Equiv.swap i j).toEmbedding).filter (fun u => u.val < k)) =
      (s.filter (fun u => u.val < k)).map (Equiv.swap i j).toEmbedding := by
  apply Finset.ext
  intro u
  simp only [Finset.mem_filter, mem_swapPositionMap, shuffleSwap_cutoff_iff i j adj k hk]

theorem prefixCount_swapPositionMap {n : ℕ} (i j : Fin n)
    (s : Finset (Fin n)) (adj : j.val = i.val + 1) (k : ℕ) (hk : k ≠ i.val + 1) :
    shufflePrefixCount (s.map (Equiv.swap i j).toEmbedding) k = shufflePrefixCount s k := by
  unfold shufflePrefixCount
  rw [swapPositionMap_filter i j s adj k hk, Finset.card_map]

theorem shuffleSwap_prefix_x_eq {p q : ℕ} (i j : Fin (p + q)) (w : ShuffleWord p q)
    (adj : j.val = i.val + 1) (k : ℕ) (hk : k ≠ i.val + 1) :
    shufflePrefixCount (shuffleSwap i j w).val k = shufflePrefixCount w.val k :=
  prefixCount_swapPositionMap i j w.val adj k hk

theorem shuffleSwap_prefix_y_eq {p q : ℕ} (i j : Fin (p + q)) (w : ShuffleWord p q)
    (adj : j.val = i.val + 1) (k : ℕ) (hk : k ≠ i.val + 1) :
    shufflePrefixCount (shuffleYPositions (shuffleSwap i j w)) k =
      shufflePrefixCount (shuffleYPositions w) k := by
  rw [shuffleSwap_y_positions]
  exact prefixCount_swapPositionMap i j (shuffleYPositions w) adj k hk

#print axioms shuffleSwap_involutive
#print axioms shuffleSwap_cutoff_iff
#print axioms shuffleSwap_prefix_x_eq
#print axioms shuffleSwap_prefix_y_eq
end KnotHolonomy.ContractRevision20261117.SourceForward0306.TE03.PureAW
