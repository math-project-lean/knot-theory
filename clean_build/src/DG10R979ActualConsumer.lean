import DG10R979ActualFamily
import DG10R979SmoothPrism
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false
open Set Function Metric Filter TopologicalSpace
open scoped ContDiff Topology Manifold unitInterval
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.DG10R979
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts SourceCapBranchedCarrier SourceActualCapInteriorModel SourceCapFilledChartedSpace
open SourceCapFilledSmoothManifold SourceActualCapIntrinsicCollar DG08 DG08.NativeCut CurrentSphereGeometry GC01

open CategoryTheory
open KnotHolonomy.Geometry.SurfaceHomology KnotHolonomy.Topology.SingularLoopClass KnotHolonomy.Topology.SingularLoopNaturality
open DG08961 CurrentSphereCycle
def ActualSmoothEdits
 (x:TargetSpectralPoint) (d:SourceWorkingDisk x) (p:ℕ)
 (f:C(Sphere2,ActualCapInterior x d (p+1) (Nat.zero_lt_succ p))) : Prop :=
 ∀(P:CapFilledCarrier x d (p+1))
 (U K:Set Sphere2) (_hU:IsOpen U) (_hK:IsClosed K) (_hKU:K⊆U)
 (b:C(Sphere2,ℝ)) (_hb:∀a,0≤b a ∧ b a≤1) (_hzero:∀a,a∉K→b a=0)
 (_hbs:ContMDiff (𝓡 2) 𝓘(ℝ,ℝ) ∞ b)
 (r:ℝ) (_hr:0<r),
 letI := capMetric x d (p+1) (Nat.zero_lt_succ p)
 letI := capFilledChartedSpace x d (p+1) (Nat.zero_lt_succ p)
 let IC := modelWithCornersEuclideanHalfSpace 4
 let e := extChartAt IC P
 (∀a∈U,(f a).val∈e.source ∧ e (f a).val∈ball (e P) (r/2)) →
 closedBall (e P) r ⊆ e.target →
 (∀z∈closedBall (e P) r,e.symm z∉actualBoundary x d (p+1) (Nat.zero_lt_succ p)) →
 ∀ε:ℝ,0<ε→∃η:ℝ,0<η ∧ η≤r/2 ∧
 ∀v:KnotHolonomy.Dots.SharedGeometry.E4,‖v‖<η→
 ∃F:C(Sphere2,ActualCapInterior x d (p+1) (Nat.zero_lt_succ p)),∃Q:f.Homotopy F,
   IsCompact (range Q) ∧
   (∀t:I,∀a∈U,(Q (t,a)).val=e.symm (e (f a).val+(t.val*b a)•v)) ∧
   (∀t:I,∀a,a∉K→Q (t,a)=f a) ∧
   (∀t:I,∀a,dist (Q (t,a)).val (f a).val<ε) ∧
   ContMDiff (𝓡 2) IC ∞ (fun a=>(F a).val) ∧
   smoothPhysicalClass x d p F=smoothPhysicalClass x d p f ∧
   let c := ((chainComplexQ Sphere2).iCycles 2).hom positiveRationalSphereCycle
   ((chainComplexQ (ActualCapInterior x d (p+1) (Nat.zero_lt_succ p))).d 3 2).hom (positiveSpherePrism Q) =
     ((chainMap F).f 2).hom c - ((chainMap f).f 2).hom c
open MP01Port MP01Physical
theorem original_selected_family_edits
 (x:TargetSpectralPoint) (d:SourceWorkingDisk x) (p:ℕ)
 (w:ℝ) (hw:0<w) (h:w<capCollarWidth x d) :
 letI := capFilledChartedSpace x d (p+1) (Nat.zero_lt_succ p)
 ∃g:Fin (p+1)→Fin 2→C(Sphere2,ActualCapInterior x d (p+1) (Nat.zero_lt_succ p)),
 (∀j i,smoothPhysicalClass x d p (g j i)=actualAdjacentMembrane x d p j i) ∧
 (∀j i,ActualRobustCover x d (p+1) (Nat.zero_lt_succ p) (g j i)) ∧
 ∀j i,ActualSmoothEdits x d p (g j i) := by
 letI := capFilledChartedSpace x d (p+1) (Nat.zero_lt_succ p)
 obtain ⟨g,hg,hclass,hcover⟩ := actual_original_family_covered x d p w hw h
 refine ⟨g,hclass,hcover,?_⟩
 intro j i P U K hU hK hKU b hb hzero hbs r hr
 exact actualSphere_small_smooth_prism x d p (g j i) P U K hU hK hKU b hb hzero hbs r hr (hg j i)
end KnotHolonomy.ContractRevision20261117.SourceForward0306.DG10R979
