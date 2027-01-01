import TE03PureShuffleEraseStep

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.TE03.PureAW

/-- Restore the old distinguished position d. The retained steps use
the exact skip embedding; the new d is selected exactly for an X. -/
def insertShuffleStepPositions {n : ℕ} (d : Fin (n+1)) (s : Finset (Fin n)) :
    Bool → Finset (Fin (n+1))
  | false => s.map (shuffleRetainedStepEmbedding d)
  | true => insert d (s.map (shuffleRetainedStepEmbedding d))

private theorem pivot_notMem_image {n : ℕ} (d : Fin (n+1)) (s : Finset (Fin n)) :
    d ∉ s.map (shuffleRetainedStepEmbedding d) := by
  intro hd
  rcases Finset.mem_map.mp hd with ⟨i, _, hi⟩
  exact Fin.succAbove_ne d i hi

theorem mem_image_retained_step {n : ℕ} (d : Fin (n+1))
    (s : Finset (Fin n)) (i : Fin n) :
    d.succAbove i ∈ s.map (shuffleRetainedStepEmbedding d) ↔ i ∈ s := by
  constructor
  · intro h
    rcases Finset.mem_map.mp h with ⟨j, hjs, hji⟩
    change d.succAbove j = d.succAbove i at hji
    have h : j = i := Fin.succAbove_right_injective hji
    exact h ▸ hjs
  · intro hi
    exact Finset.mem_map.mpr ⟨i, hi, rfl⟩

theorem mem_insertShuffleStepPositions_pivot {n : ℕ} (d : Fin (n+1))
    (s : Finset (Fin n)) (isX : Bool) :
    d ∈ insertShuffleStepPositions d s isX ↔ isX = true := by
  cases isX with
  | false =>
    constructor
    · intro h
      exact False.elim ((pivot_notMem_image d s) h)
    · intro h
      cases h
  | true =>
    constructor
    · intro _
      exact rfl
    · intro _
      exact Finset.mem_insert_self _ _

/-- Compressing after insertion forgets the distinguished step and
recovers the literal original shorter position set, for either letter. -/
theorem erase_insertShuffleStepPositions {n : ℕ} (d : Fin (n+1))
    (s : Finset (Fin n)) (isX : Bool) :
    eraseShuffleStepPositions d (insertShuffleStepPositions d s isX) = s := by
  apply Finset.ext
  intro i
  rw [mem_eraseShuffleStepPositions]
  cases isX with
  | false => exact mem_image_retained_step d s i
  | true =>
    simpa only [insertShuffleStepPositions, Finset.mem_insert, Fin.succAbove_ne, false_or]
      using mem_image_retained_step d s i

/-- Compression plus the actual old letter determines the original
position set. No membership information at d is silently discarded. -/
theorem insert_eraseShuffleStepPositions {n : ℕ} (d : Fin (n+1))
    (s : Finset (Fin (n+1))) :
    insertShuffleStepPositions d (eraseShuffleStepPositions d s) (decide (d ∈ s)) = s := by
  have himage := eraseShuffleStepPositions_map d s
  by_cases hd : d ∈ s
  · have hdec : decide (d ∈ s) = true := by simp [hd]
    rw [hdec]
    change insert d ((eraseShuffleStepPositions d s).map (shuffleRetainedStepEmbedding d)) = s
    exact (congrArg (insert d) himage).trans (Finset.insert_erase hd)
  · have hdec : decide (d ∈ s) = false := by simp [hd]
    rw [hdec]
    change (eraseShuffleStepPositions d s).map (shuffleRetainedStepEmbedding d) = s
    exact himage.trans (Finset.erase_eq_of_notMem hd)

theorem insertShuffleStepPositions_card_false {n : ℕ} (d : Fin (n+1))
    (s : Finset (Fin n)) :
    (insertShuffleStepPositions d s false).card = s.card :=
  Finset.card_map _

theorem insertShuffleStepPositions_card_true {n : ℕ} (d : Fin (n+1))
    (s : Finset (Fin n)) :
    (insertShuffleStepPositions d s true).card = s.card+1 := by
  change (insert d (s.map (shuffleRetainedStepEmbedding d))).card = s.card+1
  rw [Finset.card_insert_of_notMem (pivot_notMem_image d s), Finset.card_map]

private theorem card_insert_cast {m n : ℕ} (h : m = n) (s : Finset (Fin m)) :
    (cast (congrArg (fun k => Finset (Fin k)) h) s).card = s.card := by
  subst n
  rfl

/-- Restore an X to the literal shorter word. The only cast reindexes
(p+q)+1 as (p+1)+q, as in the erasure module. -/
def insertShuffleX {p q : ℕ} (w : ShuffleWord p q) (d : Fin (p+q+1)) :
    ShuffleWord (p+1) q :=
  ⟨cast (congrArg (fun k => Finset (Fin k)) (show p+q+1=(p+1)+q by omega))
    (insertShuffleStepPositions d w.val true), by
    exact (card_insert_cast (show p+q+1=(p+1)+q by omega) _).trans
      ((insertShuffleStepPositions_card_true d w.val).trans
        (congrArg (fun r : ℕ => r+1) w.property))⟩

/-- Restore a Y to the literal shorter word, leaving the X count fixed. -/
def insertShuffleY {p q : ℕ} (w : ShuffleWord p q) (d : Fin (p+q+1)) :
    ShuffleWord p (q+1) :=
  ⟨insertShuffleStepPositions d w.val false,
    (insertShuffleStepPositions_card_false d w.val).trans w.property⟩

end KnotHolonomy.ContractRevision20261117.SourceForward0306.TE03.PureAW
