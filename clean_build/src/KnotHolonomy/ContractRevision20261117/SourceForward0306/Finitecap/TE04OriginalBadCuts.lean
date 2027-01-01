import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.TE04OriginalTensorProjection

/-! Exact source-only CP017: both genuine bad-cut coordinate repeats, and
the unique step crossing used by the Shuffle degeneracy descent. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open CategoryTheory
open scoped Simplicial

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.TE04.NormalizedProduct
open TE03.PureAW

theorem originalPrefix_no_step {n : ℕ} (s : Finset (Fin n)) (i : Fin n) (hi : i ∉ s) :
    shufflePrefixCount s (i.val + 1) = shufflePrefixCount s i.val := by
  unfold shufflePrefixCount
  congr 1
  apply Finset.ext
  intro u
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨hu, h⟩
    refine ⟨hu, ?_⟩
    have hne : u.val ≠ i.val := fun eq => hi ((Fin.ext eq) ▸ hu)
    omega
  · rintro ⟨hu, h⟩
    exact ⟨hu, by omega⟩

theorem originalPrefix_selected_step {n : ℕ} (s : Finset (Fin n)) (i : Fin n) (hi : i ∈ s) :
    shufflePrefixCount s (i.val + 1) = shufflePrefixCount s i.val + 1 := by
  have hset : (s.filter fun u => u.val < i.val + 1) =
      insert i (s.filter fun u => u.val < i.val) := by
    apply Finset.ext
    intro u
    simp only [Finset.mem_filter, Finset.mem_insert]
    constructor
    · rintro ⟨hu, hl⟩
      by_cases hu' : u.val = i.val
      · exact Or.inl (Fin.ext hu')
      · exact Or.inr ⟨hu, by omega⟩
    · rintro (rfl | ⟨hu, hl⟩)
      · exact ⟨hi, by omega⟩
      · exact ⟨hu, by omega⟩
  have hni : i ∉ s.filter (fun u => u.val < i.val) := by simp
  unfold shufflePrefixCount
  rw [hset, Finset.card_insert_of_notMem hni]

/-- Here the first cut dimension is k+1; the old X-coordinate stays
constant at the selected position of an old Y step. -/
theorem bad_front_actual_repeat {p q k l : ℕ} (h : (k + 1) + l = p + q)
    (w : ShuffleWord p q) (i : Fin (p + q)) (hi : i.val < k + 1) (hw : i ∉ w.val) :
    let j : Fin (k + 1) := ⟨i.val, hi⟩
    let f := awFrontInGrade (k + 1) l h ≫ shuffleLeft w
    f.toOrderHom j.castSucc = f.toOrderHom j.succ := by
  apply Fin.ext
  change shufflePrefixCount w.val i.val = shufflePrefixCount w.val (i.val + 1)
  exact (originalPrefix_no_step w.val i hw).symm

/-- Here the second cut dimension is l+1. The old Y-coordinate stays
constant at the selected position of an old X step at or after the cut. -/
theorem bad_back_actual_repeat {p q k l : ℕ} (h : k + (l + 1) = p + q)
    (w : ShuffleWord p q) (i : Fin (p + q)) (hi : k ≤ i.val) (hw : i ∈ w.val) :
    let j : Fin (l + 1) := ⟨i.val - k, by have hh := i.isLt; omega⟩
    let f := awBackInGrade k (l + 1) h ≫ shuffleRight w
    f.toOrderHom j.castSucc = f.toOrderHom j.succ := by
  apply Fin.ext
  change shufflePrefixCount (shuffleYPositions w) (k + (i.val - k)) =
    shufflePrefixCount (shuffleYPositions w) (k + (i.val - k + 1))
  have hn : i ∉ shuffleYPositions w := by simp [shuffleYPositions, hw]
  rw [show k + (i.val - k) = i.val by omega,
    show k + (i.val - k + 1) = i.val + 1 by omega]
  exact (originalPrefix_no_step (shuffleYPositions w) i hn).symm

/-- Any given source X degeneracy crosses precisely an X step of the
actual word; the Y selector does not change at that step. -/
theorem actual_step_crossing_left {p q : ℕ} (w : ShuffleWord (p + 1) q) (j : Fin (p + 1)) :
    ∃ i : Fin ((p + 1) + q), i ∈ w.val ∧
      shufflePrefixCount w.val i.val = j.val ∧
      shufflePrefixCount w.val (i.val + 1) = j.val + 1 ∧
      shufflePrefixCount (shuffleYPositions w) (i.val + 1) =
        shufflePrefixCount (shuffleYPositions w) i.val := by
  let k : Fin w.val.card := ⟨j.val, by rw [w.property]; exact j.isLt⟩
  obtain ⟨i, hi, _⟩ := shuffleSelectedStep_existsUnique_rank w.val k
  refine ⟨i, hi.1, hi.2, ?_, ?_⟩
  · rw [originalPrefix_selected_step _ i hi.1]
    exact congrArg (fun v : ℕ => v + 1) hi.2
  · apply originalPrefix_no_step
    simp [shuffleYPositions, hi.1]

/-- Right factor crossing: exact complement enumeration and the
canonical unchanged X prefix at the same position. -/
theorem actual_step_crossing_right {p q : ℕ} (w : ShuffleWord p (q + 1)) (j : Fin (q + 1)) :
    ∃ i : Fin (p + (q + 1)), i ∈ shuffleYPositions w ∧
      shufflePrefixCount (shuffleYPositions w) i.val = j.val ∧
      shufflePrefixCount (shuffleYPositions w) (i.val + 1) = j.val + 1 ∧
      shufflePrefixCount w.val (i.val + 1) = shufflePrefixCount w.val i.val := by
  let k : Fin (shuffleYPositions w).card := ⟨j.val, by rw [shuffleYPositions_card]; exact j.isLt⟩
  obtain ⟨i, hi, _⟩ := shuffleSelectedStep_existsUnique_rank (shuffleYPositions w) k
  refine ⟨i, hi.1, hi.2, ?_, ?_⟩
  · rw [originalPrefix_selected_step _ i hi.1]
    exact congrArg (fun v : ℕ => v + 1) hi.2
  · apply originalPrefix_no_step
    exact (Finset.mem_sdiff.mp hi.1).2

#print axioms bad_front_actual_repeat
#print axioms bad_back_actual_repeat
#print axioms actual_step_crossing_left
#print axioms actual_step_crossing_right

end KnotHolonomy.ContractRevision20261117.SourceForward0306.TE04.NormalizedProduct
