import KnotHolonomy.ContractRevision20261117.SourceForward0306.Analytic.E06Testing

noncomputable section
set_option autoImplicit false

namespace KnotHolonomy.ContractRevision20261125.P003.P033OrderedSlotDistribution
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open NativeEuclideanL2 NativeCompactTestStages NativeMollifiers

private theorem chartDistribution_ext_linear (d r : ℕ) (T U : ChartDistribution d r)
    (h : T.toLinearMap = U.toLinearMap) : T = U := by
  cases T
  cases U
  cases h
  rfl

private theorem slot_distribution_step (d r m : ℕ) (J : WeakJetData d r m)
    (n : Fin m) (a : Fin n.val → Fin d) (j : Fin d) :
    l2Distribution d r (J.slot ⟨⟨n.val+1, Nat.succ_lt_succ n.isLt⟩, Fin.snoc a j⟩) =
      distributionDerivative d r (EuclideanSpace.basisFun (Fin d) ℝ j)
        (l2Distribution d r (J.slot ⟨⟨n.val,n.isLt.trans (Nat.lt_succ_self m)⟩,a⟩)) := by
  apply chartDistribution_ext_linear
  apply LinearMap.ext
  intro φ
  change (l2Distribution d r
      (J.slot ⟨⟨n.val+1, Nat.succ_lt_succ n.isLt⟩, Fin.snoc a j⟩)).toLinearMap φ =
    -(l2Distribution d r
       (J.slot ⟨⟨n.val,n.isLt.trans (Nat.lt_succ_self m)⟩,a⟩)).toLinearMap
         (directionalCompactTest d r (EuclideanSpace.basisFun (Fin d) ℝ j) φ)
  simpa only [l2Distribution_readback] using J.weak_step n a j φ

private theorem repeatedDistributionDerivative_append (d r : ℕ)
    (xs ys : List (NativeE d)) (T : ChartDistribution d r) :
    repeatedDistributionDerivative d r (xs ++ ys) T =
      repeatedDistributionDerivative d r ys (repeatedDistributionDerivative d r xs T) := by
  induction xs generalizing T with
  | nil => rfl
  | cons v vs ih =>
      change repeatedDistributionDerivative d r (vs ++ ys) (distributionDerivative d r v T) =
        repeatedDistributionDerivative d r ys
          (repeatedDistributionDerivative d r vs (distributionDerivative d r v T))
      exact ih (distributionDerivative d r v T)

/-- Exact old finite weak-jet slot, with directions applied in their written order. -/
theorem orderedSlot_distribution_eq (d r m : ℕ) (J : WeakJetData d r m)
    (n : ℕ) (hn : n ≤ m) (a : Fin n → Fin d) :
    l2Distribution d r (J.slot ⟨⟨n,Nat.lt_succ_of_le hn⟩,a⟩) =
      repeatedDistributionDerivative d r
        (List.ofFn (fun i : Fin n => EuclideanSpace.basisFun (Fin d) ℝ (a i)))
        (l2Distribution d r (J.slot ⟨⟨0,Nat.zero_lt_succ m⟩,Fin.elim0⟩)) := by
  induction n with
  | zero =>
      have h : a = (Fin.elim0 : Fin 0 → Fin d) := Subsingleton.elim _ _
      subst a
      rfl
  | succ n ih =>
      have hlt : n < m := Nat.lt_of_succ_le hn
      let a0 : Fin n → Fin d := Fin.init a
      let j : Fin d := a (Fin.last n)
      have hs : Fin.snoc a0 j = a := Fin.snoc_init_self a
      have hstep := slot_distribution_step d r m J ⟨n,hlt⟩ a0 j
      change l2Distribution d r (J.slot ⟨⟨n+1,Nat.lt_succ_of_le hn⟩,Fin.snoc a0 j⟩) =
        distributionDerivative d r (EuclideanSpace.basisFun (Fin d) ℝ j)
          (l2Distribution d r (J.slot ⟨⟨n,Nat.lt_succ_of_le (Nat.le_of_lt hlt)⟩,a0⟩)) at hstep
      rw [hs, ih (Nat.le_of_lt hlt) a0] at hstep
      have hlist : List.ofFn (fun i : Fin (n+1) => EuclideanSpace.basisFun (Fin d) ℝ (a i)) =
          List.ofFn (fun i : Fin n => EuclideanSpace.basisFun (Fin d) ℝ (a0 i)) ++
            [EuclideanSpace.basisFun (Fin d) ℝ j] := by
        rw [List.ofFn_succ_last] <;> rfl
      rw [hlist, repeatedDistributionDerivative_append]
      exact hstep

end KnotHolonomy.ContractRevision20261125.P003.P033OrderedSlotDistribution
