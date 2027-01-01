import KnotHolonomy.ContractRevision20261117.SourceForward0306.Analytic.E06Convergence
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open scoped Topology ENNReal BigOperators ContDiff
open MeasureTheory Filter
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306
namespace NativeEuclideanL2
open NativeMollifiers NativeMollifierApproximation NativeCompactTestStages

abbrev JetIndex (d m : ℕ) := Σ n : Fin (m+1), Fin n.val → Fin d

def weakTestPair (d r : ℕ) (u : ChartL2 d r) (φ : compactTests d r) : ℝ :=
  ∫ x : NativeE d, inner ℝ (u x) (φ.val x)

/-- Actual finite weak-derivative data in the SAME full Euclidean chart.
The weak equations define the input object; convergence, ellipticity and a
native-global identification are deliberately not fields. -/
structure WeakJetData (d r m : ℕ) where
  slot : JetIndex d m → ChartL2 d r
  weak_step : ∀ (n : Fin m) (a : Fin n.val → Fin d) (j : Fin d) (φ : compactTests d r),
    weakTestPair d r (slot ⟨⟨n.val+1,Nat.succ_lt_succ n.isLt⟩,Fin.snoc a j⟩) φ =
      -weakTestPair d r (slot ⟨⟨n.val,n.isLt.trans (Nat.lt_succ_self m)⟩,a⟩)
        (directionalCompactTest d r (EuclideanSpace.basisFun (Fin d) ℝ j) φ)

def slotApproximation (d r m : ℕ) (margin : ℝ) (hm : 0 < margin)
    (J : WeakJetData d r m) (a : JetIndex d m) (n : ℕ) : ChartL2 d r :=
  l2Mollify d r (approximationRadius margin n) (approximationRadius_pos margin hm n) (J.slot a)

theorem slotApproximation_tendsto (d r m : ℕ) (margin : ℝ) (hm : 0 < margin)
    (J : WeakJetData d r m) (a : JetIndex d m) :
    Tendsto (slotApproximation d r m margin hm J a) atTop (𝓝 (J.slot a)) :=
  l2Mollify_tendsto d r margin hm (J.slot a)

def finiteJetError (d r m : ℕ) (margin : ℝ) (hm : 0 < margin)
    (J : WeakJetData d r m) (n : ℕ) : ℝ :=
  ∑ a : JetIndex d m, ‖slotApproximation d r m margin hm J a n - J.slot a‖ ^ 2

theorem finiteJetError_tendsto (d r m : ℕ) (margin : ℝ) (hm : 0 < margin)
    (J : WeakJetData d r m) : Tendsto (finiteJetError d r m margin hm J) atTop (𝓝 0) := by
  have hh : ∀ a : JetIndex d m,
      Tendsto (fun n => ‖slotApproximation d r m margin hm J a n - J.slot a‖ ^ 2) atTop (𝓝 0) := by
    intro a
    have hc : Tendsto (fun _ : ℕ => J.slot a) atTop (𝓝 (J.slot a)) := tendsto_const_nhds
    have h := (((slotApproximation_tendsto d r m margin hm J a).sub hc).norm).pow 2
    simpa only [sub_self,norm_zero,zero_pow (by decide : (2 : ℕ) ≠ 0)] using h
  change Tendsto (fun n => ∑ a : JetIndex d m, ‖slotApproximation d r m margin hm J a n - J.slot a‖ ^ 2)
    atTop (𝓝 0)
  simpa only [Finset.sum_const_zero] using tendsto_finset_sum Finset.univ (fun a _ => hh a)

/-- The corresponding pointwise smooth candidate is built from the actual
Lp representative. Its ae equality with slotApproximation is a separate
readback obligation, not silently assumed here. -/
def smoothSlotCandidate (d r m : ℕ) (margin : ℝ) (hm : 0 < margin)
    (J : WeakJetData d r m) (a : JetIndex d m) (n : ℕ) : NativeE d → NativeE r :=
  smoothTest d r (approximationRadius margin n) (approximationRadius_pos margin hm n) (J.slot a)

theorem smoothSlotCandidate_contDiff (d r m : ℕ) (margin : ℝ) (hm : 0 < margin)
    (J : WeakJetData d r m) (a : JetIndex d m) (n : ℕ) :
    ContDiff ℝ ∞ (smoothSlotCandidate d r m margin hm J a n) :=
  smoothTest_contDiff d r _ (approximationRadius_pos margin hm n) (J.slot a)
    ((Lp.memLp (J.slot a)).locallyIntegrable (by norm_num))

#print axioms slotApproximation_tendsto
#print axioms finiteJetError_tendsto
#print axioms smoothSlotCandidate_contDiff
end NativeEuclideanL2
end KnotHolonomy.ContractRevision20261117.SourceForward0306
