import KnotHolonomy.ContractRevision20261117.SourceForward0306.Analytic.E03MollifiedCutoffCore
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open scoped Topology ENNReal ContDiff
open MeasureTheory Filter
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306
namespace NativeWeakJetFaithfulness
open NativeEuclideanL2 NativeCompactMultipliers NativeMollifiers NativeMollifierApproximation

theorem mollifiedCutoff_tensor_local (d r m : ℕ) (ε : ℝ) (hε : 0 < ε)
    (R : ℝ) (hR : 0 < R) (J : WeakJetData d r m) (x : NativeE d) (hx : ‖x‖ < R) (n : ℕ) :
    iteratedFDeriv ℝ n (mollifiedCutoffSchwartz d r m ε hε R hR J) x =
      iteratedFDeriv ℝ n (smoothTest d r ε hε (J.slot (zeroJetIndex d m))) x :=
  ((mollifiedCutoff_local_readback d r m ε hε R hR J x hx).iteratedFDeriv ℝ n).eq_of_nhds

/-- Every requested weak slot of the constructed core agrees locally with
the mollifier of that SAME original slot, with reversal handled literally. -/
theorem mollifiedCutoff_all_slots_local (d r m : ℕ) (ε : ℝ) (hε : 0 < ε)
    (R : ℝ) (hR : 0 < R) (J : WeakJetData d r m) (n : ℕ) (hn : n ≤ m)
    (a : Fin n → Fin d) (x : NativeE d) (hx : ‖x‖ < R) :
    weakSchwartzSlot d r n a (mollifiedCutoffSchwartz d r m ε hε R hR J) x =
      smoothTest d r ε hε (J.slot ⟨⟨n,Nat.lt_succ_of_le hn⟩,a⟩) x := by
  rw [weakSchwartzSlot_tensor_readback, mollifiedCutoff_tensor_local d r m ε hε R hR J x hx n]
  exact (smoothTest_orderedJet_readback d r m ε hε J n hn a x).symm

theorem mollifiedCutoff_weak_slot_ae_local (d r m : ℕ) (ε : ℝ) (hε : 0 < ε)
    (R : ℝ) (hR : 0 < R) (J : WeakJetData d r m) (a : JetIndex d m) :
    ∀ᵐ x ∂volume, ‖x‖ < R →
      (completedWeakJet d r m
        (mollifiedCutoffGraphCore d r m ε hε R hR J : SchwartzGraphCompletion d r m)).slot a x =
        smoothTest d r ε hε (J.slot a) x := by
  rw [mollifiedCutoff_completed_weak_core]
  filter_upwards [(weakSchwartzSlot d r a.1.val a.2
    (mollifiedCutoffSchwartz d r m ε hε R hR J)).coeFn_toLp 2 volume] with x hx
  intro hball
  change ((weakSchwartzSlot d r a.1.val a.2
    (mollifiedCutoffSchwartz d r m ε hε R hR J)).toLp 2 volume) x = _
  rw [hx]
  exact mollifiedCutoff_all_slots_local d r m ε hε R hR J a.1.val
    (Nat.le_of_lt_succ a.1.isLt) a.2 x hball

/-- The actual expanding-radius family eventually agrees at every fixed
point in every finite weak slot. Global L2 tail convergence is still separate. -/
theorem mollifiedCutoff_slot_eventually (d r m : ℕ) (ε : ℝ) (hε : 0 < ε)
    (J : WeakJetData d r m) (n : ℕ) (hn : n ≤ m) (a : Fin n → Fin d) (x : NativeE d) :
    ∀ᶠ k : ℕ in atTop,
      weakSchwartzSlot d r n a
        (mollifiedCutoffSchwartz d r m ε hε (k+1 : ℝ) (by positivity) J) x =
        smoothTest d r ε hε (J.slot ⟨⟨n,Nat.lt_succ_of_le hn⟩,a⟩) x := by
  obtain ⟨N,hN⟩ := exists_nat_gt ‖x‖
  filter_upwards [eventually_ge_atTop N] with k hk
  apply mollifiedCutoff_all_slots_local d r m ε hε (k+1 : ℝ) (by positivity) J n hn a x
  have hNk : (N : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  linarith

end NativeWeakJetFaithfulness
end KnotHolonomy.ContractRevision20261117.SourceForward0306
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.NativeWeakJetFaithfulness.mollifiedCutoff_all_slots_local
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.NativeWeakJetFaithfulness.mollifiedCutoff_weak_slot_ae_local
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.NativeWeakJetFaithfulness.mollifiedCutoff_slot_eventually
