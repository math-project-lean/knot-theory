import DG11R1002CanonicalBalls
import DG11R1002CompactBalls
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false
open Set Function Metric Filter TopologicalSpace
open scoped ContDiff Topology Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.DG11R1002
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts SourceCapBranchedCarrier SourceActualCapInteriorModel SourceCapFilledChartedSpace
open SourceCapFilledSmoothManifold SourceActualCapIntrinsicCollar DG08 DG08.NativeCut CurrentSphereGeometry GC01
open DG10R986 DG10R987 DG10R991
open KnotHolonomy.Dots.SharedGeometry

open DG10C993 DG10R992
open DG08961 MP01Port MP01Physical

theorem actual_compact_zero_blocks
 (x:TargetSpectralPoint) (d:SourceWorkingDisk x) (n:ℕ) (hn:0<n)
 (f g:C(Sphere2,ActualCapInterior x d n hn))
 (h:ActualSeparatedZeroBalls x d n hn f g) :
 let C:Set (Sphere2×Sphere2):={z | (f z.1).val=(g z.2).val}
 ∃K:C→Set (Sphere2×Sphere2),
 (∀z,IsCompact (K z)) ∧ (∀z,K z∩C={z.val}) ∧
 ∀z w:C,z≠w→Disjoint (K z) (K w) := by
 letI := capFilledChartedSpace x d n hn
 obtain ⟨e,he,Q,L,ρ,hρ,ht,hsep,hzero,hrest⟩:=h
 exact ⟨fun z=>(e z).symm '' closedBall (e z z) (ρ z),
   fun z=>chart_closedBall_compact (e z) (e z z) (ρ z) (ht z),hzero,hsep⟩
end KnotHolonomy.ContractRevision20261117.SourceForward0306.DG11R1002
