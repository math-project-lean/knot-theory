import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01LocalChartDifferential
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
open Set Function Topology Filter
open scoped ContDiff Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01

/-- A smooth local chart has a NONZERO actual Jacobian determinant.
Its sign is deliberately not replaced by positivity. -/
theorem smoothLocalChart_det_ne_zero {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (e : OpenPartialHomeomorph E E)
    (hf : ContDiffOn ℝ ∞ e e.source)
    (hg : ContDiffOn ℝ ∞ e.symm e.target) (x : E) (hx : x ∈ e.source) :
    (fderiv ℝ e x).toLinearMap.det ≠ 0 := by
  have h := smoothLocalChart_differential_leftInverse e hf hg x hx
  have hlin : (fderiv ℝ e.symm (e x)).toLinearMap.comp (fderiv ℝ e x).toLinearMap =
      LinearMap.id := congrArg ContinuousLinearMap.toLinearMap h
  have hd := congrArg LinearMap.det hlin
  rw [LinearMap.det_comp,LinearMap.det_id] at hd
  intro hz
  rw [hz,mul_zero] at hd
  exact zero_ne_one hd

open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109
open SourceCapBranchedCarrier SourceActualCapInteriorModel

/-- Actual original cap ambient-chart differential. The arbitrary chosen
normal complement isomorphism remains in this SAME map, and is not asserted
to be positive. The inverse is its actual already constructed chart inverse. -/
theorem actualCapAmbientChart_differential_injective (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x)
    (p : SourceActualCapNormalCharts.CapSurface x)
    (y : KnotHolonomy.Dots.SharedGeometry.E4)
    (hy : y ∈ (SourceActualCapNormalCharts.capAmbientChart x d p).source) :
    Injective (fderiv ℝ (SourceActualCapNormalCharts.capAmbientChart x d p) y) :=
  smoothLocalChart_differential_injective _
    (SourceActualCapNormalCharts.capAmbientChart_smooth x d p).1
    (SourceActualCapNormalCharts.capAmbientChart_smooth x d p).2 y hy

#print axioms smoothLocalChart_det_ne_zero
#print axioms actualCapAmbientChart_differential_injective
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
