import DG11R1025Joint
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false
open Set Function Metric Filter TopologicalSpace
open scoped ContDiff Topology Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.DG11R1025
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts SourceCapBranchedCarrier SourceActualCapInteriorModel SourceCapFilledChartedSpace
open SourceCapFilledSmoothManifold SourceActualCapIntrinsicCollar DG08 DG08.NativeCut CurrentSphereGeometry GC01
open DG10R986 DG10R987 DG10R991
open KnotHolonomy.Dots.SharedGeometry

open DG10C993 DG10R992
theorem interior_curve_readback
 (x:TargetSpectralPoint) (d:SourceWorkingDisk x) (n:ℕ) (hn:0<n)
 (Q:CapFilledCarrier x d n) (f:E4→ActualCapInterior x d n hn) (a:E4)
 (hf:ContinuousAt f a) :
 letI := capFilledChartedSpace x d n hn
 (f a).val∈(extChartAt IC Q).source →
 (fun y=>tangentNormalSplit4.symm (actualDoubleInteriorChart x d n hn true Q
   (inclusion (actualBoundary x d n hn) true (f y).val))) =ᶠ[𝓝 a]
 (fun y=>extChartAt IC Q (f y).val) := by
 letI := capFilledChartedSpace x d n hn
 intro hq
 have hq':(f a).val∈(chartAt (EuclideanHalfSpace 4) Q).source:=by
   simpa only [extChartAt_source] using hq
 have hc:ContinuousAt (fun y=>(f y).val) a:=continuous_subtype_val.continuousAt.comp hf
 filter_upwards [hc ((chartAt (EuclideanHalfSpace 4) Q).open_source.mem_nhds hq')] with y hy
 rw [actualDoubleInteriorChart_forward x d n hn true Q (f y).val ⟨hy,(f y).property⟩]
 exact tangentNormalSplit4.symm_apply_apply _

/-- First-copy interior coordinates recover the SAME native normal germ. -/
theorem interior_normal_readback
 (x:TargetSpectralPoint) (d:SourceWorkingDisk x) (n:ℕ) (hn:0<n)
 (Q:CapFilledCarrier x d n) (f g:E4→ActualCapInterior x d n hn) (a:E4)
 (hf:ContinuousAt f a) (hg:ContinuousAt g a) :
 letI := capFilledChartedSpace x d n hn
 (f a).val∈(extChartAt IC Q).source → (g a).val∈(extChartAt IC Q).source →
 (fun y=>tangentNormalSplit4.symm (actualDoubleInteriorChart x d n hn true Q
   (inclusion (actualBoundary x d n hn) true (f y).val))-
   tangentNormalSplit4.symm (actualDoubleInteriorChart x d n hn true Q
   (inclusion (actualBoundary x d n hn) true (g y).val))) =ᶠ[𝓝 a]
 (fun y=>extChartAt IC Q (f y).val-extChartAt IC Q (g y).val) := by
 letI := capFilledChartedSpace x d n hn
 intro hqf hqg
 exact (interior_curve_readback x d n hn Q f a hf hqf).sub
   (interior_curve_readback x d n hn Q g a hg hqg)
end KnotHolonomy.ContractRevision20261117.SourceForward0306.DG11R1025
