import KnotHolonomy.ContractRevision20261117.SourceForward0306.Analytic.E06Testing
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open scoped Topology ENNReal BigOperators ContDiff
open MeasureTheory Filter
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306
namespace NativeEuclideanL2
open NativeMollifiers NativeMollifierApproximation NativeCompactTestStages

theorem weakTestPair_l2Mollify (d r : ℕ) (ε : ℝ) (hε : 0 < ε)
    (u : ChartL2 d r) (φ : compactTests d r) :
    weakTestPair d r (l2Mollify d r ε hε u) φ =
      ∫ y : NativeE d, mollifier d ε hε y * weakTestPair d r (translate d r (-y) u) φ := by
  have hi := (mollifier_compact d ε hε).convolutionExists_left (μ := volume)
    (ContinuousLinearMap.lsmul ℝ ℝ) (mollifier_smooth d ε hε).continuous
    (translate_continuous d r u).locallyIntegrable 0
  rw [weakTestPair_eq_inner,real_inner_comm]
  change inner ℝ (testToL2 d r φ)
    (∫ y : NativeE d, mollifier d ε hε y • translate d r (0-y) u) = _
  have hi' : Integrable (fun y : NativeE d => mollifier d ε hε y • translate d r (0-y) u) volume := hi
  rw [← integral_inner (𝕜 := ℝ) hi' (testToL2 d r φ)]
  apply integral_congr_ae
  filter_upwards [] with y
  rw [inner_smul_right,zero_sub,real_inner_comm,← weakTestPair_eq_inner]

theorem weakTestPair_tendsto (d r : ℕ) (u : ChartL2 d r) (margin : ℝ) (hm : 0 < margin)
    (φ : compactTests d r) :
    Tendsto (fun n => weakTestPair d r (l2Mollify d r (approximationRadius margin n)
      (approximationRadius_pos margin hm n) u) φ) atTop (𝓝 (weakTestPair d r u φ)) := by
  simp only [weakTestPair_eq_inner]
  exact (l2Mollify_tendsto d r margin hm u).inner tendsto_const_nhds

theorem slotDistribution_tendsto (d r m : ℕ) (J : WeakJetData d r m)
    (margin : ℝ) (hm : 0 < margin) (a : JetIndex d m) (φ : compactTests d r) :
    Tendsto (fun n => (l2Distribution d r (slotApproximation d r m margin hm J a n)).toLinearMap φ)
      atTop (𝓝 ((l2Distribution d r (J.slot a)).toLinearMap φ)) := by
  simp only [l2Distribution_readback]
  exact weakTestPair_tendsto d r (J.slot a) margin hm φ

#print axioms weakTestPair_l2Mollify
#print axioms weakTestPair_tendsto
#print axioms slotDistribution_tendsto
end NativeEuclideanL2
end KnotHolonomy.ContractRevision20261117.SourceForward0306
