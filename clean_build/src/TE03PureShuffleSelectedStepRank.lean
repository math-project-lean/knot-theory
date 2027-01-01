import TE03PureShuffleStaircase
import Mathlib.Data.Finset.Sort

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.TE03.PureAW

/-- Mathlib's increasing enumeration lands in exactly the selected
position set, without changing the ambient finite ordinal. -/
theorem shuffleSelectedStep_exists {n : ℕ} (s : Finset (Fin n))
    (u : Fin n) (hu : u ∈ s) :
    ∃ j : Fin s.card, s.orderEmbOfFin rfl j = u := by
  change u ∈ Set.range (s.orderEmbOfFin (rfl : s.card = s.card))
  rw [Finset.range_orderEmbOfFin]
  exact hu

/-- The strict prefix of the selected position at index j is exactly
the image of the smaller ordinal of size j under the same enumeration. -/
theorem shuffleSelectedStep_rank {n : ℕ} (s : Finset (Fin n)) (j : Fin s.card) :
    shufflePrefixCount s (s.orderEmbOfFin rfl j).val = j.val := by
  let e : Fin s.card ↪o Fin n := s.orderEmbOfFin rfl
  let inc : Fin j.val ↪ Fin s.card :=
    ⟨fun i => ⟨i.val, Nat.lt_trans i.isLt j.isLt⟩, by
      intro i i' h
      exact Fin.ext (congrArg (fun u : Fin s.card => u.val) h)⟩
  let f : Fin j.val ↪ Fin n := inc.trans e.toEmbedding
  have heq : (Finset.univ : Finset (Fin j.val)).map f =
      s.filter (fun u => u.val < (e j).val) := by
    apply Finset.ext
    intro u
    constructor
    · intro hu
      rcases Finset.mem_map.mp hu with ⟨i, _, hi⟩
      change e (inc i) = u at hi
      subst u
      apply Finset.mem_filter.mpr
      refine ⟨Finset.orderEmbOfFin_mem s rfl (inc i), ?_⟩
      have hij : inc i < j := i.isLt
      exact e.strictMono hij
    · intro hu
      rcases Finset.mem_filter.mp hu with ⟨hus, huj⟩
      obtain ⟨i, hi⟩ := shuffleSelectedStep_exists s u hus
      change e i = u at hi
      subst u
      have hij : i.val < j.val := by
        by_contra hnot
        have hjile : j ≤ i := Nat.le_of_not_gt hnot
        exact (not_lt_of_ge (e.strictMono.monotone hjile)) huj
      refine Finset.mem_map.mpr ⟨⟨i.val, hij⟩, Finset.mem_univ _, ?_⟩
      change e (inc ⟨i.val, hij⟩) = e i
      exact congrArg (fun v : Fin s.card => e v) (Fin.ext rfl)
  change (s.filter (fun u => u.val < (e j).val)).card = j.val
  rw [← heq, Finset.card_map, Finset.card_univ, Fintype.card_fin]

/-- Every selected position has exactly the rank that enumerates it. -/
theorem shuffleSelectedStep_eq_iff_rank {n : ℕ} (s : Finset (Fin n))
    (j : Fin s.card) (u : Fin n) (hu : u ∈ s) :
    s.orderEmbOfFin rfl j = u ↔ shufflePrefixCount s u.val = j.val := by
  constructor
  · intro h
    rw [← h]
    exact shuffleSelectedStep_rank s j
  · intro hr
    obtain ⟨i, hi⟩ := shuffleSelectedStep_exists s u hu
    have hri := shuffleSelectedStep_rank s i
    rw [hi] at hri
    have hij : i = j := Fin.ext (hri.symm.trans hr)
    exact hij ▸ hi

/-- Existence and uniqueness in the old selected step set, not merely
in an auxiliary sorted representation of that set. -/
theorem shuffleSelectedStep_existsUnique_rank {n : ℕ} (s : Finset (Fin n))
    (j : Fin s.card) :
    ∃! u : Fin n, u ∈ s ∧ shufflePrefixCount s u.val = j.val := by
  refine ⟨s.orderEmbOfFin rfl j,
    ⟨Finset.orderEmbOfFin_mem s rfl j, shuffleSelectedStep_rank s j⟩, ?_⟩
  intro u h
  exact ((shuffleSelectedStep_eq_iff_rank s j u h.1).mpr h.2).symm

end KnotHolonomy.ContractRevision20261117.SourceForward0306.TE03.PureAW
