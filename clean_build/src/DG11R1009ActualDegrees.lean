import DG11R1009PhysicalContinuity
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false
open Set Function Metric Filter TopologicalSpace
open scoped ContDiff Topology Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.DG11R1009
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts SourceCapBranchedCarrier SourceActualCapInteriorModel SourceCapFilledChartedSpace
open SourceCapFilledSmoothManifold SourceActualCapIntrinsicCollar DG08 DG08.NativeCut CurrentSphereGeometry GC01
open DG10R986 DG10R987 DG10R991
open KnotHolonomy.Dots.SharedGeometry

open DG10C993 DG10R992
open DG11R996
/-- Honest separated coordinate balls for one SAME physical pair.
No positive-orientation claim is attached to the source charts. -/
def ActualSeparatedRelativeDegrees
 (x:TargetSpectralPoint) (d:SourceWorkingDisk x) (n:ℕ) (hn:0<n)
 (f g:C(Sphere2,ActualCapInterior x d n hn)) : Prop :=
 letI := capFilledChartedSpace x d n hn
 let C: Set (Sphere2×Sphere2):={z | (f z.1).val=(g z.2).val}
 ∃e:C→OpenPartialHomeomorph (Sphere2×Sphere2) E4,
 (∀z,(z:Sphere2×Sphere2)∈(e z).source) ∧
 ∃Q:C→CapFilledCarrier x d n,∃L:C→(E4≃L[ℝ]E4),∃ρ:C→ℝ,
 ∃hρ:(∀z,0<ρ z),
 (∀z,closedBall (e z z) (ρ z)⊆(e z).target) ∧
 (∀z w:C,z≠w→Disjoint ((e z).symm '' closedBall (e z z) (ρ z))
    ((e w).symm '' closedBall (e w w) (ρ w))) ∧
 (∀z,((e z).symm '' closedBall (e z z) (ρ z))∩C={z.val}) ∧
 ∀z,
 let H:E4→E4:=fun y=>extChartAt IC (Q z) (g ((e z).symm y).2).val-
   extChartAt IC (Q z) (f ((e z).symm y).1).val
 H (e z z)=0 ∧
 HasFDerivAt H (L z:E4→L[ℝ]E4) (e z z) ∧
 (∀u∈closedBall (e z z) (ρ z),
  (f ((e z).symm u).1).val∈(extChartAt IC (Q z)).source ∧
  (g ((e z).symm u).2).val∈(extChartAt IC (Q z)).source) ∧
 (∀u∈closedBall (e z z) (ρ z),u≠e z z→∀t:ℝ,t∈Icc (0:ℝ) 1→
 L z (u-e z z)+t • (H u-L z (u-e z z))≠0) ∧
 CenteredRelativeAction H (e z z) (L z) (ρ z) (hρ z)

/-- Open the original separated-ball supplier ONCE and preserve all e,Q,L,ρ.
The nonlinear normal itself, not merely its derivative, acts by sign(det L). -/
theorem actual_pair_relative_degrees
 (x:TargetSpectralPoint) (d:SourceWorkingDisk x) (n:ℕ) (hn:0<n)
 (f g:C(Sphere2,ActualCapInterior x d n hn))
 (h:DG11R1002.ActualSeparatedZeroBalls x d n hn f g) :
 ActualSeparatedRelativeDegrees x d n hn f g := by
 classical
 letI := capFilledChartedSpace x d n hn
 obtain ⟨e,he,Q,L,ρ,hρ,ht,hsep,hzero,hloc⟩:=h
 refine ⟨e,he,Q,L,ρ,hρ,ht,hsep,hzero,?_⟩
 intro z
 let H:E4→E4:=fun y=>extChartAt IC (Q z) (g ((e z).symm y).2).val-
   extChartAt IC (Q z) (f ((e z).symm y).1).val
 have hz:H (e z z)=0:=by
   dsimp [H]
   rw [(e z).left_inv (he z),z.property,sub_self]
 have hc:ContinuousOn H (closedBall (e z z) (ρ z)):=
   actual_normal_continuous_closedBall x d n hn f g (e z) (Q z)
     (e z z) (ρ z) (ht z) (hloc z).2.1
 exact ⟨hz,(hloc z).1,(hloc z).2.1,(hloc z).2.2,
   centered_same_ball_action H (e z z) (L z) (ρ z) (hρ z) hc (hloc z).2.2⟩
end KnotHolonomy.ContractRevision20261117.SourceForward0306.DG11R1009
