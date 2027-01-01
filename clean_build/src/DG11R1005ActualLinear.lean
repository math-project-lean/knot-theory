import DG11R1005E4Linear
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false
open Set Function Metric Filter TopologicalSpace
open scoped ContDiff Topology Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.DG11R1005
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts SourceCapBranchedCarrier SourceActualCapInteriorModel SourceCapFilledChartedSpace
open SourceCapFilledSmoothManifold SourceActualCapIntrinsicCollar DG08 DG08.NativeCut CurrentSphereGeometry GC01
open DG10R986 DG10R987 DG10R991
open KnotHolonomy.Dots.SharedGeometry

open DG10C993 DG10R992
open DG11R996 DifferentialGeometry.Topology
/-- The actual second-minus-first normal derivative selected by the original
DG10 chart has the ORIGINAL relative homology action sign(det L). -/
theorem actual_normal_linear_degree
 (x:TargetSpectralPoint) (d:SourceWorkingDisk x) (n:ℕ) (hn:0<n)
 (f g:C(Sphere2,ActualCapInterior x d n hn)) (z:Sphere2×Sphere2)
 (h:ActualZeroHomotopyAt x d n hn f g z) :
 letI := capFilledChartedSpace x d n hn
 ∃e:OpenPartialHomeomorph (Sphere2×Sphere2) E4,z∈e.source ∧
 ∃Q:CapFilledCarrier x d n,
 (f z.1).val∈(extChartAt IC Q).source ∧ (g z.2).val∈(extChartAt IC Q).source ∧
 let H:E4→E4:=fun y=>extChartAt IC Q (g (e.symm y).2).val-extChartAt IC Q (f (e.symm y).1).val
 ∃L:E4≃L[ℝ]E4,HasFDerivAt H (L:E4→L[ℝ]E4) (e z) ∧
 integralRelativeHomologyMap 4 (L:C(E4,E4)) (linear_puncture L) =
   (SignType.sign (LinearMap.det L.toLinearMap):ℤ) • LinearMap.id := by
 letI := capFilledChartedSpace x d n hn
 obtain ⟨e,he,Q,hqf,hqg,L,hd,_⟩:=h
 exact ⟨e,he,Q,hqf,hqg,L,hd,e4_linear_relative_degree L⟩
end KnotHolonomy.ContractRevision20261117.SourceForward0306.DG11R1005
