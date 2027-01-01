import KnotHolonomy.ContractRevision20261117.SourceForward0306.Analytic.E06OrderedReadback

/-! Fixed E03: faithfulness for the already constructed actual Euclidean
weak-jet object. Native-global I03/I10 identification remains unsupplied.
No new carrier or desired faithfulness premise is introduced. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open scoped Topology ENNReal ContDiff
open MeasureTheory Filter
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306
namespace NativeWeakJetFaithfulness
open NativeEuclideanL2 NativeMollifiers NativeMollifierApproximation NativeCompactTestStages

theorem weakTestPair_separates_L2 (d r : ℕ) (u v : ChartL2 d r)
    (h : ∀φ : compactTests d r, weakTestPair d r u φ = weakTestPair d r v φ) : u = v := by
  apply Lp.ext
  exact ae_eq_of_compact_test_pairing d r u v
    ((Lp.memLp u).locallyIntegrable (by norm_num))
    ((Lp.memLp v).locallyIntegrable (by norm_num)) h

/-- Weak equations plus actual IBP/mollifier readback determine every
mollified slot from the zeroth L2 slot, without a smooth representative of J. -/
theorem mollified_slots_eq_of_zero (d r m : ℕ) (J J' : WeakJetData d r m)
    (h0 : J.slot (zeroJetIndex d m) = J'.slot (zeroJetIndex d m))
    (ε : ℝ) (hε : 0 < ε) (a : JetIndex d m) :
    l2Mollify d r ε hε (J.slot a) = l2Mollify d r ε hε (J'.slot a) := by
  rcases a with ⟨⟨n,hn⟩,a⟩
  have he : smoothTest d r ε hε (J.slot ⟨⟨n,hn⟩,a⟩) =
      smoothTest d r ε hε (J'.slot ⟨⟨n,hn⟩,a⟩) := by
    funext x
    rw [smoothTest_orderedJet_readback d r m ε hε J n (Nat.le_of_lt_succ hn) a x,
      smoothTest_orderedJet_readback d r m ε hε J' n (Nat.le_of_lt_succ hn) a x, h0]
  apply Lp.ext
  exact (l2Mollify_ae_smoothTest d r ε hε _).trans
    ((Filter.EventuallyEq.of_eq he).trans (l2Mollify_ae_smoothTest d r ε hε _).symm)

/-- Actual zeroth-slot injectivity: all original weak derivative slots are
unique in L2, by the proved approximation identity, not an assumed embedding. -/
theorem weakJet_slot_eq_of_zero (d r m : ℕ) (J J' : WeakJetData d r m)
    (h0 : J.slot (zeroJetIndex d m) = J'.slot (zeroJetIndex d m))
    (a : JetIndex d m) : J.slot a = J'.slot a := by
  have he : slotApproximation d r m 1 (by norm_num) J a =
      slotApproximation d r m 1 (by norm_num) J' a := by
    funext k
    exact mollified_slots_eq_of_zero d r m J J' h0 _
      (approximationRadius_pos 1 (by norm_num) k) a
  have hJ := slotApproximation_tendsto d r m 1 (by norm_num) J a
  have hJ' := slotApproximation_tendsto d r m 1 (by norm_num) J' a
  rw [he] at hJ
  exact tendsto_nhds_unique hJ hJ'

theorem weakJet_zeroSlot_injective (d r m : ℕ) :
    Function.Injective (fun J : WeakJetData d r m => J.slot (zeroJetIndex d m)) := by
  intro J J' h0
  have hs : J.slot = J'.slot := funext (weakJet_slot_eq_of_zero d r m J J' h0)
  cases J
  cases J'
  cases hs
  rfl

/-- Equality of the actual zeroth distribution action determines the whole
original weak-jet data object, using the same compact vector tests. -/
theorem weakJet_eq_of_zero_test_action (d r m : ℕ) (J J' : WeakJetData d r m)
    (h : ∀φ : compactTests d r,
      weakTestPair d r (J.slot (zeroJetIndex d m)) φ =
        weakTestPair d r (J'.slot (zeroJetIndex d m)) φ) : J = J' :=
  weakJet_zeroSlot_injective d r m (weakTestPair_separates_L2 d r _ _ h)

end NativeWeakJetFaithfulness
end KnotHolonomy.ContractRevision20261117.SourceForward0306
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.NativeWeakJetFaithfulness.weakTestPair_separates_L2
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.NativeWeakJetFaithfulness.weakJet_zeroSlot_injective
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.NativeWeakJetFaithfulness.weakJet_eq_of_zero_test_action
