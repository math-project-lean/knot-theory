import KnotHolonomy.ContractRevision20261117.SourceForward0306.Analytic.E03CompletedSlots
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open scoped Topology ENNReal ContDiff
open MeasureTheory Filter
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306
namespace NativeWeakJetFaithfulness
open NativeEuclideanL2 NativeCompactMultipliers NativeMollifiers NativeCompactTestStages

theorem completedWeakSlot_weak_step (d r m : ℕ) (u : SchwartzGraphCompletion d r m)
    (n : Fin m) (a : Fin n.val → Fin d) (j : Fin d) (φ : compactTests d r) :
    weakTestPair d r (completedWeakSlot d r m
      ⟨⟨n.val+1,Nat.succ_lt_succ n.isLt⟩,Fin.snoc a j⟩ u) φ =
      -weakTestPair d r (completedWeakSlot d r m
        ⟨⟨n.val,n.isLt.trans (Nat.lt_succ_self m)⟩,a⟩ u)
        (directionalCompactTest d r (EuclideanSpace.basisFun (Fin d) ℝ j) φ) := by
  refine UniformSpace.Completion.induction_on u ?_ ?_
  · simp only [weakTestPair_eq_inner]
    exact isClosed_eq (by fun_prop) (by fun_prop)
  · intro f
    rw [completedWeakSlot_core, completedWeakSlot_core]
    exact (graphCoreWeakJet d r m f).weak_step n a j φ

/-- Actual map from the SAME graph completion into the previously defined
weak-jet object. Its weak equations are proved on the completion. -/
def completedWeakJet (d r m : ℕ) (u : SchwartzGraphCompletion d r m) : WeakJetData d r m where
  slot a := completedWeakSlot d r m a u
  weak_step n a j φ := completedWeakSlot_weak_step d r m u n a j φ

theorem completedWeakJet_core (d r m : ℕ) (f : SchwartzGraphCore d r m) :
    completedWeakJet d r m (f : SchwartzGraphCompletion d r m) = graphCoreWeakJet d r m f := by
  apply weakJet_zeroSlot_injective d r m
  exact completedWeakSlot_core d r m f (zeroJetIndex d m)

theorem completedWeakJet_zero_core (d r m : ℕ) (f : SchwartzGraphCore d r m) :
    (completedWeakJet d r m (f : SchwartzGraphCompletion d r m)).slot (zeroJetIndex d m) =
      (schwartzReadout d r m f).toLp 2 volume := by
  rw [completedWeakJet_core, graphCoreWeakJet_zero]

/-- The literal finite coefficient projections separate the actual L2
coefficient vector. Reversal is involutive, so no tensor coordinate is lost. -/
theorem tensorWeakBlocks_separate_L2 (d r n : ℕ)
    (u v : Lp (TensorCoefficientHilbert d r n) 2 (volume : Measure (NativeE d)))
    (h : ∀a : Fin n → Fin d,
      (tensorWeakBlockCLM d r n a).compLpL 2 volume u =
        (tensorWeakBlockCLM d r n a).compLpL 2 volume v) : u = v := by
  have he : ∀a : Fin n → Fin d, ∀ᵐx ∂volume,
      tensorWeakBlockCLM d r n a (u x) = tensorWeakBlockCLM d r n a (v x) := by
    intro a
    filter_upwards [(tensorWeakBlockCLM d r n a).coeFn_compLpL u,
      (tensorWeakBlockCLM d r n a).coeFn_compLpL v] with x hx hy
    have hh := congrArg (fun z : ChartL2 d r => z x) (h a)
    simpa only [hx,hy] using hh
  apply Lp.ext
  filter_upwards [ae_all_iff.mpr he] with x hx
  ext p
  have hh := congrArg (fun z : NativeE r => z p.2) (hx (fun i => p.1 i.rev))
  change (u x) ((fun i => p.1 i.rev.rev),p.2) = (v x) ((fun i => p.1 i.rev.rev),p.2) at hh
  simpa only [Fin.rev_rev] using hh

theorem completedWeakJet_injective (d r m : ℕ) : Function.Injective (completedWeakJet d r m) := by
  intro u v huv
  apply completedGraphJets_injective d r m
  funext n
  apply tensorWeakBlocks_separate_L2 d r n.val
  intro a
  exact congrArg (fun J : WeakJetData d r m => J.slot ⟨n,a⟩) huv

/-- Faithful actual Euclidean H0 readout on the SAME graph completion,
not an identification with the original native H0 or native Hm. -/
theorem completedWeakH0_injective (d r m : ℕ) :
    Function.Injective (completedWeakSlot d r m (zeroJetIndex d m)) := by
  intro u v huv
  apply completedWeakJet_injective d r m
  exact weakJet_zeroSlot_injective d r m huv

end NativeWeakJetFaithfulness
end KnotHolonomy.ContractRevision20261117.SourceForward0306
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.NativeWeakJetFaithfulness.completedWeakSlot_weak_step
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.NativeWeakJetFaithfulness.completedWeakJet_core
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.NativeWeakJetFaithfulness.completedWeakH0_injective
