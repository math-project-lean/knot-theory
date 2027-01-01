import P040FourOrientation
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 300000
set_option maxRecDepth 4000
set_option warningAsError false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Manifold CategoryTheory
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P040OriginalXGeometry
open KnotHolonomy.Dots.SharedGeometry
open CT04ActualGP02MarkPatchGlue CT04ActualOriginalAmbientSmoothMarkCoherence
variable {Y : Type} [TopologicalSpace Y] [T2Space Y]

/-- The original native chart mark depends only on the actual chart germ. -/
theorem nativeMark_eq_of_chart_germ (e f : OpenPartialHomeomorph Y E4) (p : Y)
    (he : p ∈ e.source) (hf : p ∈ f.source) (same : (e : Y → E4) =ᶠ[𝓝 p] f)
    (z : DifferentialGeometry.Topology.integralLocalHomology 4 (0 : E4)) :
    (actualNativeChartAtPointEquiv e p he).symm z =
      (actualNativeChartAtPointEquiv f p hf).symm z := by
  have hpoint : e p = f p := same.eq_of_nhds
  have hcont : ContinuousAt (e.symm : E4 → Y) (e p) :=
    e.continuousAt_symm (e.map_source he)
  have hsame : (fun v : E4 => f (e.symm v)) =ᶠ[𝓝 (e p)] id := by
    have htend : Tendsto (e.symm : E4 → Y) (𝓝 (e p)) (𝓝 p) := by
      simpa only [e.left_inv he] using hcont.tendsto
    have h := htend.eventually same
    filter_upwards [h,e.open_target.mem_nhds (e.map_source he)] with v hv ht
    exact hv.symm.trans (e.right_inv ht)
  have hder : HasFDerivAt (CT01IntegralPositiveNativeChartGerm.actualRelativeChartOverlap e f)
      (ContinuousLinearMap.id ℝ E4) (e p) := by
    exact (hasFDerivAt_id (e p)).congr_of_eventuallyEq hsame
  exact (nativeFourChartMarks_eq_of_positive_overlap e f p he hf hder.differentiableAt
    (by rw [hder.fderiv]; simp) z).symm

#print axioms nativeMark_eq_of_chart_germ
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P040OriginalXGeometry
