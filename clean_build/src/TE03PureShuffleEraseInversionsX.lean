import TE03PureShuffleErasePrefix

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open scoped BigOperators

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.TE03.PureAW

/-- The same Y-before-X inversion count, expressed on the literal
finite set of X positions before imposing any fixed cardinality. -/
def shuffleInversionsOn {n : ℕ} (s : Finset (Fin n)) : ℕ :=
  ∑ i ∈ s, shufflePrefixCount (Finset.univ \ s) i.val

theorem shuffleInversions_eq_on {p q : ℕ} (w : ShuffleWord p q) :
    shuffleInversions w = shuffleInversionsOn w.val := rfl

theorem shuffleInversionsOn_cast {n m : ℕ} (e : n = m) (s : Finset (Fin n)) :
    shuffleInversionsOn (cast (congrArg (fun k => Finset (Fin k)) e) s) =
      shuffleInversionsOn s := by
  subst m
  rfl

theorem shuffleInversions_left_positions {p q : ℕ} (w : ShuffleWord (p+1) q) :
    shuffleInversions w = shuffleInversionsOn (shuffleLeftStepPositions w) := by
  unfold shuffleLeftStepPositions
  exact (shuffleInversions_eq_on w).trans
    (shuffleInversionsOn_cast (show (p+1)+q = p+q+1 by omega) w.val).symm

/-- At a retained position, the old strict Y-prefix differs from
the new one precisely when the deleted step was an earlier Y. -/
theorem eraseShuffleStepYPrefix_at_retained {n : ℕ} (d : Fin (n+1))
    (s : Finset (Fin (n+1))) (i : Fin n) :
    shufflePrefixCount (Finset.univ \ eraseShuffleStepPositions d s) i.val +
        (if d ∉ s ∧ d.val ≤ i.val then 1 else 0) =
      shufflePrefixCount (Finset.univ \ s) (d.succAbove i).val := by
  rw [← eraseShuffleStepPositions_compl, skip_value]
  by_cases hi : i.val < d.val
  · have hno : ¬ (d ∉ s ∧ d.val ≤ i.val) :=
      fun hh => (Nat.not_le_of_lt hi) hh.2
    rw [ite_eq_left hi, ite_eq_right hno, Nat.add_zero]
    exact eraseShufflePrefix_before d (Finset.univ \ s) i.val (Nat.le_of_lt hi)
  · have hle : d.val ≤ i.val := Nat.le_of_not_gt hi
    rw [ite_eq_right hi]
    simpa only [Finset.mem_sdiff, Finset.mem_univ, true_and, hle, and_true]
      using eraseShufflePrefix_after d (Finset.univ \ s) i.val hle

theorem eraseShuffleStepYPrefix_at_retained_of_X {n : ℕ} (d : Fin (n+1))
    (s : Finset (Fin (n+1))) (hd : d ∈ s) (i : Fin n) :
    shufflePrefixCount (Finset.univ \ eraseShuffleStepPositions d s) i.val =
      shufflePrefixCount (Finset.univ \ s) (d.succAbove i).val := by
  have hno : ¬ (d ∉ s ∧ d.val ≤ i.val) := fun h => h.1 hd
  simpa only [ite_eq_right hno, Nat.add_zero]
    using eraseShuffleStepYPrefix_at_retained d s i

/-- The unique inversion contribution removed with the chosen X is
the number of old Y positions strictly before the deleted step. -/
theorem shuffleInversionsOn_eraseX {n : ℕ} (d : Fin (n+1))
    (s : Finset (Fin (n+1))) (hd : d ∈ s) :
    shuffleInversionsOn s = shuffleInversionsOn (eraseShuffleStepPositions d s) +
      shufflePrefixCount (Finset.univ \ s) d.val := by
  let g : Fin (n+1) → ℕ := fun i => shufflePrefixCount (Finset.univ \ s) i.val
  have hretained : (∑ i ∈ s.erase d, g i) =
      shuffleInversionsOn (eraseShuffleStepPositions d s) := by
    rw [← eraseShuffleStepPositions_map d s, Finset.sum_map]
    unfold shuffleInversionsOn
    apply Finset.sum_congr rfl
    intro i _
    exact (eraseShuffleStepYPrefix_at_retained_of_X d s hd i).symm
  calc
    shuffleInversionsOn s = (∑ i ∈ s.erase d, g i) + g d :=
      (Finset.sum_erase_add s g hd).symm
    _ = shuffleInversionsOn (eraseShuffleStepPositions d s) +
        shufflePrefixCount (Finset.univ \ s) d.val :=
      congrArg (fun a : ℕ => a + g d) hretained

/-- Exact inversion count for the old word of bidegree (p+1,q)
and the actual shortened word obtained by deleting the selected X. -/
theorem shuffleInversions_eraseShuffleX {p q : ℕ} (w : ShuffleWord (p+1) q)
    (d : Fin (p+q+1)) (hd : d ∈ shuffleLeftStepPositions w) :
    shuffleInversions w = shuffleInversions (eraseShuffleX w d hd) +
      shufflePrefixCount (Finset.univ \ shuffleLeftStepPositions w) d.val := by
  rw [shuffleInversions_left_positions w, shuffleInversions_eq_on (eraseShuffleX w d hd)]
  exact shuffleInversionsOn_eraseX d (shuffleLeftStepPositions w) hd

end KnotHolonomy.ContractRevision20261117.SourceForward0306.TE03.PureAW
