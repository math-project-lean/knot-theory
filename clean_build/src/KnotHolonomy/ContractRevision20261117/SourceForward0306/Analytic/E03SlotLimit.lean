import KnotHolonomy.ContractRevision20261117.SourceForward0306.Analytic.E03
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open scoped Topology ENNReal ContDiff
open MeasureTheory Filter
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306
namespace NativeWeakJetFaithfulness
open NativeEuclideanL2 NativeMollifiers NativeMollifierApproximation NativeCompactTestStages

theorem weakTestPair_tendsto_of_L2 (d r : ℕ) (u : ℕ → ChartL2 d r) (v : ChartL2 d r)
    (hu : Tendsto u atTop (𝓝 v)) (φ : compactTests d r) :
    Tendsto (fun k => weakTestPair d r (u k) φ) atTop (𝓝 (weakTestPair d r v φ)) := by
  have hc : Continuous (fun w : ChartL2 d r => inner ℝ w (testToL2 d r φ)) := by fun_prop
  simpa only [weakTestPair_eq_inner, Function.comp_def] using (hc.tendsto v).comp hu

/-- Construct the original weak-jet data object from actual L2 slot limits.
The defining weak equations are proved by the continuous integral actions,
not received as new fields or an assumed closed-domain property. -/
def weakJetOfSlotLimits (d r m : ℕ) (J : ℕ → WeakJetData d r m)
    (u : JetIndex d m → ChartL2 d r)
    (hu : ∀a, Tendsto (fun k => (J k).slot a) atTop (𝓝 (u a))) : WeakJetData d r m where
  slot := u
  weak_step n a j φ := by
    let hi : JetIndex d m := ⟨⟨n.val+1,Nat.succ_lt_succ n.isLt⟩,Fin.snoc a j⟩
    let lo : JetIndex d m := ⟨⟨n.val,n.isLt.trans (Nat.lt_succ_self m)⟩,a⟩
    let ψ := directionalCompactTest d r (EuclideanSpace.basisFun (Fin d) ℝ j) φ
    have hhi := weakTestPair_tendsto_of_L2 d r (fun k => (J k).slot hi) (u hi) (hu hi) φ
    have hlo := (weakTestPair_tendsto_of_L2 d r (fun k => (J k).slot lo) (u lo) (hu lo) ψ).neg
    have he : (fun k => weakTestPair d r ((J k).slot hi) φ) =
        (fun k => -weakTestPair d r ((J k).slot lo) ψ) := by
      funext k
      exact (J k).weak_step n a j φ
    rw [he] at hhi
    exact tendsto_nhds_unique hhi hlo

theorem weakJetOfSlotLimits_slot (d r m : ℕ) (J : ℕ → WeakJetData d r m)
    (u : JetIndex d m → ChartL2 d r)
    (hu : ∀a, Tendsto (fun k => (J k).slot a) atTop (𝓝 (u a))) (a : JetIndex d m) :
    (weakJetOfSlotLimits d r m J u hu).slot a = u a := rfl

/-- Faithfulness consumed by the production limit: no two limits with the
same zeroth distribution can define different higher weak derivatives. -/
theorem weakJetOfSlotLimits_eq_of_zero_distribution (d r m : ℕ)
    (J : ℕ → WeakJetData d r m) (u : JetIndex d m → ChartL2 d r)
    (hu : ∀a, Tendsto (fun k => (J k).slot a) atTop (𝓝 (u a)))
    (V : WeakJetData d r m)
    (h0 : ∀φ : compactTests d r,
      weakTestPair d r (u (zeroJetIndex d m)) φ =
        weakTestPair d r (V.slot (zeroJetIndex d m)) φ) :
    weakJetOfSlotLimits d r m J u hu = V :=
  weakJet_eq_of_zero_test_action d r m _ V h0

end NativeWeakJetFaithfulness
end KnotHolonomy.ContractRevision20261117.SourceForward0306
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.NativeWeakJetFaithfulness.weakTestPair_tendsto_of_L2
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.NativeWeakJetFaithfulness.weakJetOfSlotLimits
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.NativeWeakJetFaithfulness.weakJetOfSlotLimits_eq_of_zero_distribution
