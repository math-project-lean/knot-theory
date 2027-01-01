import KnotHolonomy.ContractRevision20261117.SourceForward0306.Analytic.E06
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Analytic.E05Closure
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Analytic.E06Continuity
import Mathlib.MeasureTheory.Function.LpSpace.Complete
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open scoped Topology ENNReal
open MeasureTheory Filter
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306
namespace NativeEuclideanL2
open NativeMollifiers NativeMollifierApproximation

/-- The Bochner average of the ACTUAL strongly continuous translation orbit.
Its value lives in literal real Euclidean L2, not an assumed Sobolev carrier. -/
def l2Mollify (d r : ℕ) (ε : ℝ) (hε : 0 < ε) (u : ChartL2 d r) : ChartL2 d r :=
  coefficientConvolution d ε hε (fun z => translate d r z u) 0

theorem l2Mollify_norm_le (d r : ℕ) (ε : ℝ) (hε : 0 < ε) (u : ChartL2 d r) :
    ‖l2Mollify d r ε hε u‖ ≤ ‖u‖ :=
  coefficientConvolution_bound d ε hε (fun z => translate d r z u)
    (translate_continuous d r u) ‖u‖ (norm_nonneg _) (fun z => le_of_eq (translate_norm d r z u)) 0

theorem approximationRadius_tendsto (margin : ℝ) :
    Tendsto (approximationRadius margin) atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => 1 / ((n : ℝ)+1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hm : Tendsto (fun _ : ℕ => margin) atTop (𝓝 margin) := tendsto_const_nhds
  change Tendsto (fun n : ℕ => margin / ((n : ℝ)+1)) atTop (𝓝 0)
  simpa only [mul_one_div, mul_zero] using hm.mul h

theorem mollifier_supports_tendsto (d : ℕ) (margin : ℝ) (hm : 0 < margin) :
    Tendsto (fun n => Function.support (mollifier d (approximationRadius margin n)
      (approximationRadius_pos margin hm n))) atTop (𝓝 (0 : NativeE d)).smallSets := by
  apply tendsto_smallSets_iff.2
  intro t ht
  obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhds_iff.mp ht
  filter_upwards [(approximationRadius_tendsto margin).eventually (gt_mem_nhds hδ)] with n hn
  intro x hx
  apply hball
  rw [Metric.mem_ball,dist_zero_right]
  have hr : ‖x‖ < approximationRadius margin n := by
    by_contra h
    exact hx (mollifier_zero_of_radius d (approximationRadius margin n)
      (approximationRadius_pos margin hm n) x (le_of_not_gt h))
  exact hr.trans hn

/-- Actual L2 convergence; translation continuity and the unit-mass kernel
are proved producers, not convergence hypotheses. -/
theorem l2Mollify_tendsto (d r : ℕ) (margin : ℝ) (hm : 0 < margin) (u : ChartL2 d r) :
    Tendsto (fun n => l2Mollify d r (approximationRadius margin n)
      (approximationRadius_pos margin hm n) u) atTop (𝓝 u) := by
  have hzero : Tendsto (fun z => translate d r z u) (𝓝 0) (𝓝 u) := by
    simpa only [translate_zero] using (translate_continuous d r u).tendsto 0
  have hcg : Tendsto (Function.uncurry (fun (_ : ℕ) (z : NativeE d) => translate d r z u))
      (atTop ×ˢ 𝓝 (0 : NativeE d)) (𝓝 u) := hzero.comp tendsto_snd
  change Tendsto (fun n => convolution
    (mollifier d (approximationRadius margin n) (approximationRadius_pos margin hm n))
    (fun z => translate d r z u) (ContinuousLinearMap.lsmul ℝ ℝ) volume (0 : NativeE d)) atTop (𝓝 u)
  exact convolution_tendsto_right
    (Eventually.of_forall (fun n x => mollifier_nonneg d _ (approximationRadius_pos margin hm n) x))
    (Eventually.of_forall (fun n => mollifier_integral d _ (approximationRadius_pos margin hm n)))
    (mollifier_supports_tendsto d margin hm)
    (Eventually.of_forall (fun _ => (translate_continuous d r u).aestronglyMeasurable))
    hcg tendsto_const_nhds

#print axioms l2Mollify_norm_le
#print axioms mollifier_supports_tendsto
#print axioms l2Mollify_tendsto
end NativeEuclideanL2
end KnotHolonomy.ContractRevision20261117.SourceForward0306
