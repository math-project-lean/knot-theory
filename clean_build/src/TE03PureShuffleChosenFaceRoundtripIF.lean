import TE03PureShuffleChosenFaceInverse
import TE03PureShuffleAdjacentSign

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.TE03.PureAW

theorem chosenOrderEmb_eq_of_rank {n r : ℕ} (t : Finset (Fin n))
    (ht : t.card = r) (k : Fin r) (i : Fin n) (hi : i ∈ t)
    (h : shufflePrefixCount t i.val = k.val) : t.orderEmbOfFin ht k = i := by
  subst r
  exact (shuffleSelectedStep_eq_iff_rank t k i hi).mpr h

theorem chosenInverse_pivots_forward {n r : ℕ} (u : ShuffleChosenFaceSource n r) :
    let z := shuffleChosenFaceForward u
    shuffleChosenInverseStep z.1.val z.1.property z.2 =
        shuffleChosenDeletionStep u.val.2 ∧
      shuffleChosenInverseVertex z.1.val z.1.property z.2 = u.val.2 := by
  let z := shuffleChosenFaceForward u
  let s := u.val.1.val
  let hs := u.val.1.property
  let v := u.val.2
  let d := shuffleChosenDeletionStep v
  let t := z.1.val
  let ht : t.card = r := z.1.property
  let j := z.2
  change shuffleChosenInverseStep t ht j = d ∧ shuffleChosenInverseVertex t ht j = v
  have nonlast_vertex (hv : v.val ≠ n+1) (hj : j.val ≠ r+1)
      (hstep : shuffleChosenInverseStep t ht j = d) :
      shuffleChosenInverseVertex t ht j = v := by
    have hdv : d.castSucc = v :=
      Fin.ext (shuffleChosenDeletionStep_nonlast_val v hv)
    exact (ite_eq_right hj).trans ((congrArg (fun a : Fin (n+1) => a.castSucc) hstep).trans hdv)
  by_cases hlv : v.val = n+1
  · have hJlast : j.val = r+1 := by
      exact congrArg (fun k : Fin (r+2) => k.val)
        (shuffleChosenFactorRank_last s hs v hlv)
    have hJzero : j.val ≠ 0 := by omega
    have hstep : shuffleChosenInverseStep t ht j = Fin.last n := by
      unfold shuffleChosenInverseStep
      rw [dite_eq_right hJzero, dite_eq_left hJlast]
    exact ⟨hstep.trans (shuffleChosenSteps_last v hlv).2.symm,
      (ite_eq_left hJlast).trans (Fin.ext hlv).symm⟩
  · by_cases h0v : v.val = 0
    · have hj0 : j.val = 0 := shuffleChosenFactorRank_first_val s hs v h0v
      have hjl : j.val ≠ r+1 := by omega
      have hd0 : d = 0 := by
        apply Fin.ext
        simpa only [Fin.val_zero]
          using (shuffleChosenDeletionStep_nonlast_val v hlv).trans h0v
      have hstep : shuffleChosenInverseStep t ht j = d :=
        (dite_eq_left hj0).trans hd0.symm
      exact ⟨hstep, nonlast_vertex hlv hjl hstep⟩
    · let oldPrev := shuffleChosenPreviousStep v
      have hnear : oldPrev.val+1 = d.val := by
        change (shuffleChosenPreviousStep v).val+1 = (shuffleChosenDeletionStep v).val
        rw [shuffleChosenPreviousStep_val, shuffleChosenDeletionStep_nonlast_val v hlv]
        omega
      let i : Fin n := ⟨oldPrev.val, by
        have hd := d.isLt
        omega⟩
      have hskip : d.succAbove i = oldPrev := by
        have hlt : i.castSucc < d := by
          change oldPrev.val < d.val
          omega
        exact (Fin.succAbove_of_castSucc_lt d i hlt).trans (Fin.ext rfl)
      have hOld : oldPrev ∈ s := u.property.1
      have hi : i ∈ t :=
        (mem_eraseShuffleStepPositions d s i).mpr (hskip.symm ▸ hOld)
      have hSame : shufflePrefixCount t i.val = shufflePrefixCount s oldPrev.val := by
        have hle : i.val ≤ d.val := by
          change oldPrev.val ≤ d.val
          omega
        exact eraseShufflePrefix_before d s i.val hle
      have hOne : shufflePrefixCount s d.val = shufflePrefixCount s oldPrev.val+1 :=
        prefixCount_at_next_step s hnear.symm hOld
      have hJ : j.val = shufflePrefixCount s d.val :=
        shuffleChosenFactorRank_nonlast_val s hs v hlv
      have hJzero : j.val ≠ 0 := by omega
      have hJle : j.val ≤ r := shuffleChosenFactorRank_nonlast_le s hs v u.property hlv
      have hJlast : j.val ≠ r+1 := by omega
      have hrank : shufflePrefixCount t i.val = j.val-1 := by omega
      have hanchor : shuffleChosenInverseAnchor t ht j hJzero hJlast = i := by
        unfold shuffleChosenInverseAnchor
        exact chosenOrderEmb_eq_of_rank t ht _ i hi hrank
      have hisucc : i.succ = d := Fin.ext hnear
      have hstep : shuffleChosenInverseStep t ht j = d := by
        unfold shuffleChosenInverseStep
        rw [dite_eq_right hJzero, dite_eq_right hJlast, hanchor]
        exact hisucc
      exact ⟨hstep, nonlast_vertex hlv hJlast hstep⟩

/-- The literal old chosen-face label is recovered, including its
selected positions and exact deleted vertex. -/
theorem shuffleChosenFaceInverse_forward {n r : ℕ} (u : ShuffleChosenFaceSource n r) :
    shuffleChosenFaceInverse (shuffleChosenFaceForward u) = u := by
  let z := shuffleChosenFaceForward u
  let d := shuffleChosenDeletionStep u.val.2
  let s := u.val.1.val
  have hp := chosenInverse_pivots_forward u
  change (shuffleChosenInverseStep z.1.val z.1.property z.2 = d) ∧
    (shuffleChosenInverseVertex z.1.val z.1.property z.2 = u.val.2) at hp
  have hset : shuffleChosenInversePositions z.1.val z.1.property z.2 = s := by
    change insertShuffleStepPositions (shuffleChosenInverseStep z.1.val z.1.property z.2)
      (eraseShuffleStepPositions d s) true = s
    rw [hp.1]
    have hd : d ∈ s := u.property.2
    have hbool : decide (d ∈ s) = true := by simp [hd]
    have hinv := insert_eraseShuffleStepPositions d s
    rw [hbool] at hinv
    exact hinv
  apply Subtype.ext
  apply Prod.ext
  · apply Subtype.ext
    exact hset
  · exact hp.2

end KnotHolonomy.ContractRevision20261117.SourceForward0306.TE03.PureAW
