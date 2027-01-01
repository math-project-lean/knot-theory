import Portion036
import InnerTrace036
import TraceMetric036
import TraceDensity036
import StokesPlane036
noncomputable section
open Set Filter Topology Function MeasureTheory
open scoped ContDiff RealInnerProductSpace Topology
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 335000
set_option maxRecDepth 18000
set_option linter.unusedSectionVars false

namespace Knot036.Coh
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open NativeFiniteJets NativeTargetJets NativeInvariantSmoothing NativeExteriorJets
open I13OriginalNormalizedConjugation KnotHolonomy.P007I13.GaugeTrace
open Knot036.Chart Knot036.Trivial Knot036.Forms OX07
open GG29Construction

universe u v

open Knot036.Gaussian
variable {W : Set Plane} {R : Plane → Frame4} {Γ : TangentConn} {h : Plane → ℝ}
    {V : Type v} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (d : FrameFacts W R Γ h) (f : Plane → V) (s : Plane → Plane →L[ℝ] V)

include d in
theorem chart_divergence (hf : ContDiffOn ℝ ∞ f W) (hs : ContDiffOn ℝ ∞ s W)
    (hk : HasCompactSupport s) (hu : tsupport s ⊆ W)
    (a b : Plane → ℝ) (ha : IntegrableOn a W) (hb : IntegrableOn b W)
    (hra : ∀ z ∈ W, a z =
      h z ^ 2 * ∑ j, inner ℝ (fderiv ℝ f z (R z (unit j))) (s z (R z (unit j))))
    (hrb : ∀ z ∈ W, b z =
      h z ^ 2 * inner ℝ (f z) (-∑ j, (fderiv ℝ s z (R z (unit j)) (R z (unit j)) -
        s z (Γ z (R z (unit j)) (R z (unit j)))))) :
    (∫ z in W, a z) = ∫ z in W, b z := by
  let α := pairedOne f s
  have hα := pairedOne_smooth f s hf hs
  let v := metricDual R α
  let v' := fun z => h z ^ 2 • v z
  have hv : ContDiffOn ℝ ∞ v W := metricDual_smooth d _ hα
  have hv' : ContDiffOn ℝ ∞ v' W := (d.half.pow 2).smul hv
  have hsub : tsupport v' ⊆ tsupport s := by
    refine closure_minimal ?_ (isClosed_tsupport _)
    intro z hz
    apply subset_tsupport
    intro hzero
    have hz' : pairedOne f s z = 0 := by
      ext u
      simp [pairedOne_read,hzero]
    have hc : WithLp.toLp 2 (fun i => pairedOne f s z (R z (unit i))) = (0 : Plane) := by
      ext i
      simp [hz']
    exact hz (by simp only [v', v, metricDual, α, hc, map_zero, smul_zero])
  have hdiv := div_integral_zero W d.domain v' hv'
    (hk.of_isClosed_subset (isClosed_tsupport _) hsub) (hsub.trans hu)
  apply sub_eq_zero.mp
  rw [← integral_sub ha hb, ← hdiv]
  apply setIntegral_congr_fun d.domain.measurableSet
  intro z hz
  have hnh := d.domain.mem_nhds hz
  have hvd := (hv.contDiffAt hnh).differentiableAt (by simp)
  have hfd := (hf.contDiffAt hnh).differentiableAt (by simp)
  have hsd := (hs.contDiffAt hnh).differentiableAt (by simp)
  change a z - b z = _
  rw [hra z hz,hrb z hz,← mul_sub,inner_neg_right,sub_neg_eq_add,inner_sum,
    ← Finset.sum_add_distrib]
  refine Eq.trans ?_ (density_trace d v z hz hvd).symm
  congr 1
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [show ((R z).symm (fderiv ℝ v z (R z (unit j)) +
      Γ z (R z (unit j)) (v z))) j = _ from dual_derivative d _ hα z hz (R z (unit j)) j]
  exact (pairedOne_derivative f s z hfd hsd _ _ _).symm

#print axioms chart_divergence
end Knot036.Coh
end
