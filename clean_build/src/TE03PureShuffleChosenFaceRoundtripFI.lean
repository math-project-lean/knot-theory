import TE03PureShuffleChosenFaceInverse
import TE03PureShuffleAdjacentSign

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.TE03.PureAW

theorem chosenOrderEmb_prefixRank {n r : ℕ}
    (t : Finset (Fin n)) (hc : t.card = r) (j : Fin r) :
    shufflePrefixCount t (t.orderEmbOfFin hc j).val = j.val := by
  subst r
  exact shuffleSelectedStep_rank t j

/-- The inserted label's actual forward rank is exactly the requested
factor face, including both endpoints and the interior anchor case. -/
theorem shuffleChosenInverse_factorRank {n r : ℕ} (t : Finset (Fin n))
    (hc : t.card = r) (j : Fin (r + 2)) :
    shuffleChosenFactorRank (shuffleChosenInversePositions t hc j)
        (shuffleChosenInversePositions_card t hc j) (shuffleChosenInverseVertex t hc j) = j := by
  let s := shuffleChosenInversePositions t hc j
  let v := shuffleChosenInverseVertex t hc j
  let hs : s.card = r + 1 := shuffleChosenInversePositions_card t hc j
  change shuffleChosenFactorRank s hs v = j
  apply Fin.ext
  by_cases hl : j.val = r + 1
  · have hv : v.val = n + 1 := by
      simp [v, shuffleChosenInverseVertex, hl]
    rw [shuffleChosenFactorRank_last s hs v hv]
    exact hl.symm
  · by_cases hz : j.val = 0
    · have hv : v.val = 0 := by
        simp [v, shuffleChosenInverseVertex, shuffleChosenInverseStep, hz]
      rw [shuffleChosenFactorRank_first_val s hs v hv]
      exact hz.symm
    · let a := shuffleChosenInverseAnchor t hc j hz hl
      let d := shuffleChosenInverseStep t hc j
      have hd : d = a.succ := by
        simp [d, shuffleChosenInverseStep, hz, hl, a]
      have hv : v = d.castSucc := ite_eq_right hl
      have hvn : v.val ≠ n + 1 := by
        rw [hv]
        change d.val ≠ n + 1
        exact Nat.ne_of_lt d.isLt
      have hdel : shuffleChosenDeletionStep v = d :=
        shuffleChosenInverse_deletionStep t hc j
      have hprevAt : shuffleChosenPreviousStep a.succ.castSucc = a.castSucc := by
        apply Fin.ext
        change a.val + 1 - 1 = a.val
        omega
      have hprev : shuffleChosenPreviousStep v = a.castSucc := by
        simpa only [hv, hd] using hprevAt
      have hprevMem : a.castSucc ∈ s := by
        have h := shuffleChosenAt_previous s v (shuffleChosenInverse_chosenAt t hc j)
        exact hprev ▸ h
      have hadj : d.val = a.val + 1 :=
        congrArg (fun z : Fin (n+1) => z.val) hd
      have he : eraseShuffleStepPositions d s = t := by
        have h := shuffleChosenInverse_erase t hc j
        change eraseShuffleStepPositions (shuffleChosenDeletionStep v) s = t at h
        rw [hdel] at h
        exact h
      have hbefore := eraseShufflePrefix_before d s a.val (show a.val ≤ d.val by omega)
      rw [he] at hbefore
      have haRank : shufflePrefixCount t a.val = j.val - 1 := by
        exact chosenOrderEmb_prefixRank t hc ⟨j.val - 1, by
          have hj := j.isLt
          omega⟩
      rw [shuffleChosenFactorRank_nonlast_val s hs v hvn, hdel]
      calc
        shufflePrefixCount s d.val = shufflePrefixCount s a.val + 1 :=
          prefixCount_at_next_step s (i := a.castSucc) (j := d) hadj hprevMem
        _ = shufflePrefixCount t a.val + 1 := congrArg (fun x : ℕ => x + 1) hbefore.symm
        _ = j.val := by omega

/-- Erasing again after inserting this chosen-color label gives the same
shortened support and the same requested factor vertex. -/
theorem shuffleChosenFaceForward_inverse {n r : ℕ} (u : ShuffleChosenFaceTarget n r) :
    shuffleChosenFaceForward (shuffleChosenFaceInverse u) = u := by
  apply Prod.ext
  · apply Subtype.ext
    exact shuffleChosenInverse_erase u.1.val u.1.property u.2
  · exact shuffleChosenInverse_factorRank u.1.val u.1.property u.2

#print axioms shuffleChosenInverse_factorRank
#print axioms shuffleChosenFaceForward_inverse
end KnotHolonomy.ContractRevision20261117.SourceForward0306.TE03.PureAW
