import TE03PureShuffleChosenFaceForward
import TE03PureShuffleSelectedStepRank
import TE03PureShuffleInsertStep

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.TE03.PureAW

def shuffleChosenInverseAnchor {n r : ℕ}
    (t : Finset (Fin n)) (hc : t.card = r) (j : Fin (r+2))
    (hz : j.val ≠ 0) (hl : j.val ≠ r+1) : Fin n :=
  t.orderEmbOfFin hc ⟨j.val-1, by
    have hj := j.isLt
    omega⟩

/-- Restore the chosen step: prepend at factor rank zero, append at
rank r+1, and otherwise put it immediately after chosen step j-1. -/
def shuffleChosenInverseStep {n r : ℕ} (t : Finset (Fin n))
    (hc : t.card = r) (j : Fin (r+2)) : Fin (n+1) :=
  if hz : j.val = 0 then 0
  else if hl : j.val = r+1 then Fin.last n
  else (shuffleChosenInverseAnchor t hc j hz hl).succ

/-- The final factor face deletes the final old vertex; other faces
delete the vertex with the same value as the newly inserted step. -/
def shuffleChosenInverseVertex {n r : ℕ} (t : Finset (Fin n))
    (hc : t.card = r) (j : Fin (r+2)) : Fin (n+2) :=
  if j.val = r+1 then Fin.last (n+1)
  else (shuffleChosenInverseStep t hc j).castSucc

def shuffleChosenInversePositions {n r : ℕ} (t : Finset (Fin n))
    (hc : t.card = r) (j : Fin (r+2)) : Finset (Fin (n+1)) :=
  insertShuffleStepPositions (shuffleChosenInverseStep t hc j) t true

theorem shuffleChosenInversePositions_card {n r : ℕ} (t : Finset (Fin n))
    (hc : t.card = r) (j : Fin (r+2)) :
    (shuffleChosenInversePositions t hc j).card = r+1 :=
  (insertShuffleStepPositions_card_true (shuffleChosenInverseStep t hc j) t).trans
    (congrArg (fun k : ℕ => k+1) hc)

theorem shuffleChosenInverse_deletionStep {n r : ℕ} (t : Finset (Fin n))
    (hc : t.card = r) (j : Fin (r+2)) :
    shuffleChosenDeletionStep (shuffleChosenInverseVertex t hc j) =
      shuffleChosenInverseStep t hc j := by
  by_cases hl : j.val = r+1
  · have hz : j.val ≠ 0 := by omega
    have hv : shuffleChosenInverseVertex t hc j = Fin.last (n+1) := by
      simp [shuffleChosenInverseVertex, hl]
    have hd : shuffleChosenInverseStep t hc j = Fin.last n := by
      simp [shuffleChosenInverseStep, hl]
    have hlast : shuffleChosenDeletionStep (Fin.last (n+1)) = Fin.last n := by
      apply Fin.ext
      change min (n+1) n = n
      exact min_eq_right (by omega)
    simpa only [hv, hd] using hlast
  · have hv : shuffleChosenInverseVertex t hc j = (shuffleChosenInverseStep t hc j).castSucc :=
      ite_eq_right hl
    have hcast (d : Fin (n+1)) : shuffleChosenDeletionStep d.castSucc = d := by
      apply Fin.ext
      change min d.val n = d.val
      exact min_eq_left (by have h := d.isLt; omega)
    simpa only [hv] using hcast (shuffleChosenInverseStep t hc j)

theorem shuffleChosenInverse_chosenAt {n r : ℕ} (t : Finset (Fin n))
    (hc : t.card = r) (j : Fin (r+2)) :
    shuffleChosenAt (shuffleChosenInversePositions t hc j) (shuffleChosenInverseVertex t hc j) := by
  have hnew : shuffleChosenInverseStep t hc j ∈ shuffleChosenInversePositions t hc j :=
    (mem_insertShuffleStepPositions_pivot (shuffleChosenInverseStep t hc j) t true).mpr rfl
  change shuffleChosenPreviousStep (shuffleChosenInverseVertex t hc j) ∈
      shuffleChosenInversePositions t hc j ∧
    shuffleChosenDeletionStep (shuffleChosenInverseVertex t hc j) ∈
      shuffleChosenInversePositions t hc j
  refine ⟨?_, ?_⟩
  · by_cases hl : j.val = r+1
    · have hz : j.val ≠ 0 := by omega
      have hv : shuffleChosenInverseVertex t hc j = Fin.last (n+1) := by
        simp [shuffleChosenInverseVertex, hl]
      have hd : shuffleChosenInverseStep t hc j = Fin.last n := by
        simp [shuffleChosenInverseStep, hl]
      have hprev : shuffleChosenPreviousStep (Fin.last (n+1)) = Fin.last n := by
        apply Fin.ext
        change n+1-1 = n
        omega
      simpa only [hv, hprev, ← hd] using hnew
    · by_cases hz : j.val = 0
      · have hd : shuffleChosenInverseStep t hc j = 0 := by
          simp [shuffleChosenInverseStep, hz]
        have hv : shuffleChosenInverseVertex t hc j = 0 :=
          (ite_eq_right hl).trans (congrArg (fun z : Fin (n+1) => z.castSucc) hd)
        have hprev : shuffleChosenPreviousStep (0 : Fin (n+2)) = 0 := by
          apply Fin.ext
          simp [shuffleChosenPreviousStep]
        simpa only [hv, hprev, ← hd] using hnew
      · let a : Fin n := shuffleChosenInverseAnchor t hc j hz hl
        have ha : a ∈ t := by
          exact Finset.orderEmbOfFin_mem t hc _
        have hd : shuffleChosenInverseStep t hc j = a.succ := by
          simp [shuffleChosenInverseStep, hz, hl, a]
        have hv : shuffleChosenInverseVertex t hc j = a.succ.castSucc := by
          simp [shuffleChosenInverseVertex, hl, hd]
        have hprev : shuffleChosenPreviousStep a.succ.castSucc = a.castSucc := by
          apply Fin.ext
          change a.val+1-1 = a.val
          omega
        rw [hv, hprev, shuffleChosenInversePositions, hd, ← Fin.succAbove_succ_self a]
        change a.succ.succAbove a ∈ insert a.succ
          (t.map (shuffleRetainedStepEmbedding a.succ))
        exact Finset.mem_insert.mpr
          (Or.inr (Finset.mem_map.mpr ⟨a, ha, rfl⟩))
  · exact (shuffleChosenInverse_deletionStep t hc j).symm ▸ hnew

theorem shuffleChosenInverse_erase {n r : ℕ} (t : Finset (Fin n))
    (hc : t.card = r) (j : Fin (r+2)) :
    eraseShuffleStepPositions
        (shuffleChosenDeletionStep (shuffleChosenInverseVertex t hc j))
        (shuffleChosenInversePositions t hc j) = t := by
  rw [shuffleChosenInverse_deletionStep]
  exact erase_insertShuffleStepPositions (shuffleChosenInverseStep t hc j) t true

/-- Actual inverse label, with the original retained positions,
chosen-letter condition, and omitted vertex explicitly exposed. -/
def shuffleChosenFaceInverse {n r : ℕ} (u : ShuffleChosenFaceTarget n r) :
    ShuffleChosenFaceSource n r :=
  ⟨⟨⟨shuffleChosenInversePositions u.1.val u.1.property u.2,
    shuffleChosenInversePositions_card u.1.val u.1.property u.2⟩,
    shuffleChosenInverseVertex u.1.val u.1.property u.2⟩,
    shuffleChosenInverse_chosenAt u.1.val u.1.property u.2⟩

end KnotHolonomy.ContractRevision20261117.SourceForward0306.TE03.PureAW
