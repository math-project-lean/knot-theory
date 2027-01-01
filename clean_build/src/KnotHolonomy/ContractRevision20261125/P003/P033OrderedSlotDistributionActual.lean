import KnotHolonomy.ContractRevision20261125.P003.P033OrderedSlotDistribution

noncomputable section
set_option autoImplicit false

namespace KnotHolonomy.ContractRevision20261125.P003.P033OrderedSlotDistribution
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open NativeEuclideanL2 NativeCompactTestStages NativeMollifiers

/-- Apply the ordered-slot equality to an actual compact smooth test from the original stage carrier. -/
theorem c0306_175_orderedSlot_distribution_test (d r m : ℕ) (J : WeakJetData d r m)
    (n : ℕ) (hn : n ≤ m) (a : Fin n → Fin d) (φ : compactTests d r) :
    weakTestPair d r (J.slot ⟨⟨n,Nat.lt_succ_of_le hn⟩,a⟩) φ =
      (repeatedDistributionDerivative d r
        (List.ofFn (fun i : Fin n => EuclideanSpace.basisFun (Fin d) ℝ (a i)))
        (l2Distribution d r (J.slot ⟨⟨0,Nat.zero_lt_succ m⟩,Fin.elim0⟩))).toLinearMap φ := by
  have h := congrArg (fun T : ChartDistribution d r => T.toLinearMap φ)
    (orderedSlot_distribution_eq d r m J n hn a)
  simpa only [l2Distribution_readback] using h

end KnotHolonomy.ContractRevision20261125.P003.P033OrderedSlotDistribution

#check KnotHolonomy.ContractRevision20261125.P003.P033OrderedSlotDistribution.orderedSlot_distribution_eq
#check KnotHolonomy.ContractRevision20261125.P003.P033OrderedSlotDistribution.c0306_175_orderedSlot_distribution_test
#print axioms KnotHolonomy.ContractRevision20261125.P003.P033OrderedSlotDistribution.orderedSlot_distribution_eq
#print axioms KnotHolonomy.ContractRevision20261125.P003.P033OrderedSlotDistribution.c0306_175_orderedSlot_distribution_test
