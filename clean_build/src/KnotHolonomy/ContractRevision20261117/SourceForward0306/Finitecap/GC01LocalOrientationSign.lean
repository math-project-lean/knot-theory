import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01LocalChartDeterminant
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
open Set Function Topology Filter
open scoped ContDiff Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01

/-- The genuine local chart Jacobian varies continuously on its source. -/
theorem smoothLocalChart_det_continuousAt {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e : OpenPartialHomeomorph E E) (hf : ContDiffOn ℝ ∞ e e.source)
    (x : E) (hx : x ∈ e.source) :
    ContinuousAt (fun y => (fderiv ℝ e y).det) x := by
  have hc := ((hf x hx).contDiffAt (e.open_source.mem_nhds hx)).continuousAt_fderiv (by simp)
  exact ContinuousLinearMap.continuous_det.continuousAt.comp hc

/-- A smooth chart may have either orientation. Its ACTUAL sign, obtained
from its determinant, is locally constant; it is not silently set to +1. -/
theorem smoothLocalChart_positiveSign_locallyConstant {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (e : OpenPartialHomeomorph E E)
    (hf : ContDiffOn ℝ ∞ e e.source)
    (hg : ContDiffOn ℝ ∞ e.symm e.target) (x : E) (hx : x ∈ e.source) :
    ∀ᶠ y in 𝓝 x, (0 < (fderiv ℝ e y).det ↔ 0 < (fderiv ℝ e x).det) := by
  have hc := smoothLocalChart_det_continuousAt e hf x hx
  have hn : (fderiv ℝ e x).det ≠ 0 := smoothLocalChart_det_ne_zero e hf hg x hx
  by_cases hp : 0 < (fderiv ℝ e x).det
  · have he : ∀ᶠ y in 𝓝 x, 0 < (fderiv ℝ e y).det :=
      hc.eventually ((isOpen_lt continuous_const continuous_id).mem_nhds hp)
    filter_upwards [he] with y hy
    exact iff_of_true hy hp
  · have hm : (fderiv ℝ e x).det < 0 := lt_of_le_of_ne (le_of_not_gt hp) hn
    have he : ∀ᶠ y in 𝓝 x, (fderiv ℝ e y).det < 0 :=
      hc.eventually ((isOpen_lt continuous_id continuous_const).mem_nhds hm)
    filter_upwards [he] with y hy
    exact iff_of_false (not_lt_of_ge hy.le) hp

#print axioms smoothLocalChart_det_continuousAt
#print axioms smoothLocalChart_positiveSign_locallyConstant
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
