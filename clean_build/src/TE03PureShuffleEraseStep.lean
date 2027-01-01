import TE03PureShuffleStaircase
import Mathlib.Data.Fin.SuccPred

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.TE03.PureAW

/-- Retain exactly the positions whose lifts through the hole d belong
to the chosen set of steps. The deleted position has no preimage. -/
def eraseShuffleStepPositions {n : ℕ} (d : Fin (n+1))
    (s : Finset (Fin (n+1))) : Finset (Fin n) :=
  Finset.univ.filter (fun i : Fin n => d.succAbove i ∈ s)

@[simp] theorem mem_eraseShuffleStepPositions {n : ℕ} (d : Fin (n+1))
    (s : Finset (Fin (n+1))) (i : Fin n) :
    i ∈ eraseShuffleStepPositions d s ↔ d.succAbove i ∈ s := by
  simp only [eraseShuffleStepPositions, Finset.mem_filter, Finset.mem_univ, true_and]

def shuffleRetainedStepEmbedding {n : ℕ} (d : Fin (n+1)) :
    Fin n ↪ Fin (n+1) :=
  ⟨d.succAbove, Fin.succAbove_right_injective⟩

/-- Under the actual skip embedding, compression identifies the
shortened selected steps with exactly the old selected steps minus d. -/
theorem eraseShuffleStepPositions_map {n : ℕ} (d : Fin (n+1))
    (s : Finset (Fin (n+1))) :
    (eraseShuffleStepPositions d s).map (shuffleRetainedStepEmbedding d) =
      s.erase d := by
  apply Finset.ext
  intro u
  constructor
  · intro hu
    rcases Finset.mem_map.mp hu with ⟨i, hi, hiu⟩
    change d.succAbove i = u at hiu
    subst u
    exact Finset.mem_erase.mpr
      ⟨Fin.succAbove_ne d i, (mem_eraseShuffleStepPositions d s i).mp hi⟩
  · intro hu
    rcases Finset.mem_erase.mp hu with ⟨hud, hus⟩
    obtain ⟨i, hi⟩ : ∃ i : Fin n, d.succAbove i = u :=
      Fin.exists_succAbove_eq_iff.mpr hud
    refine Finset.mem_map.mpr ⟨i, ?_, hi⟩
    exact (mem_eraseShuffleStepPositions d s i).mpr (hi.symm ▸ hus)

theorem eraseShuffleStepPositions_card {n : ℕ} (d : Fin (n+1))
    (s : Finset (Fin (n+1))) :
    (eraseShuffleStepPositions d s).card = (s.erase d).card := by
  rw [← eraseShuffleStepPositions_map d s, Finset.card_map]

theorem eraseShuffleStepPositions_card_of_mem {n : ℕ} (d : Fin (n+1))
    (s : Finset (Fin (n+1))) (hd : d ∈ s) :
    (eraseShuffleStepPositions d s).card = s.card - 1 := by
  rw [eraseShuffleStepPositions_card, Finset.card_erase_of_mem hd]

theorem eraseShuffleStepPositions_card_of_notMem {n : ℕ} (d : Fin (n+1))
    (s : Finset (Fin (n+1))) (hd : d ∉ s) :
    (eraseShuffleStepPositions d s).card = s.card := by
  rw [eraseShuffleStepPositions_card, Finset.erase_eq_of_notMem hd]

private theorem card_castStepPositions {m n : ℕ} (h : m = n)
    (s : Finset (Fin m)) :
    (cast (congrArg (fun k => Finset (Fin k)) h) s).card = s.card := by
  subst n
  rfl

/-- Only the trivial arithmetic reindexing of a word of degree
(p+1)+q to degree (p+q)+1. The set still records exactly the X steps. -/
def shuffleLeftStepPositions {p q : ℕ} (w : ShuffleWord (p+1) q) :
    Finset (Fin (p+q+1)) :=
  cast (congrArg (fun k => Finset (Fin k))
    (show (p+1)+q = p+q+1 by omega)) w.val

theorem shuffleLeftStepPositions_card {p q : ℕ} (w : ShuffleWord (p+1) q) :
    (shuffleLeftStepPositions w).card = p+1 := by
  unfold shuffleLeftStepPositions
  exact (card_castStepPositions (show (p+1)+q = p+q+1 by omega) w.val).trans w.property

/-- Delete a chosen X step from the actual word of bidegree (p+1,q).
The hole is indexed in the common total step degree (p+q)+1. -/
def eraseShuffleX {p q : ℕ} (w : ShuffleWord (p+1) q)
    (d : Fin (p+q+1)) (hd : d ∈ shuffleLeftStepPositions w) :
    ShuffleWord p q :=
  ⟨eraseShuffleStepPositions d (shuffleLeftStepPositions w), by
    exact (eraseShuffleStepPositions_card_of_mem d _ hd).trans
      ((congrArg (fun a : ℕ => a - 1) (shuffleLeftStepPositions_card w)).trans (by omega))
    ⟩

/-- Delete a chosen Y step from the actual word of bidegree (p,q+1).
Since the chosen position is not an X step, the X count is unchanged. -/
def eraseShuffleY {p q : ℕ} (w : ShuffleWord p (q+1))
    (d : Fin (p+q+1)) (hd : d ∉ w.val) : ShuffleWord p q :=
  ⟨eraseShuffleStepPositions d w.val, by
    rw [eraseShuffleStepPositions_card_of_notMem d _ hd]
    exact w.property⟩

end KnotHolonomy.ContractRevision20261117.SourceForward0306.TE03.PureAW
