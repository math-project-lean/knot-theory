import DG10R979SmallCylinder
import DG10R979EndpointSmooth
import DG08OriginalSmoothFamily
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
theorem actualSphere_small_smooth_prism
 (x:TargetSpectralPoint) (d:SourceWorkingDisk x) (p:ℕ)
 (f:C(Sphere2,ActualCapInterior x d (p+1) (Nat.zero_lt_succ p))) (P:CapFilledCarrier x d (p+1))
 (U K:Set Sphere2) (hU:IsOpen U) (hK:IsClosed K) (hKU:K⊆U)
 (b:C(Sphere2,ℝ)) (hb:∀a,0≤b a ∧ b a≤1) (hzero:∀a,a∉K→b a=0)
 (hbs:ContMDiff (𝓡 2) 𝓘(ℝ,ℝ) ∞ b)
 (r:ℝ) (hr:0<r) :
 letI := capMetric x d (p+1) (Nat.zero_lt_succ p)
 letI := capFilledChartedSpace x d (p+1) (Nat.zero_lt_succ p)
 let IC := modelWithCornersEuclideanHalfSpace 4
 let e := extChartAt IC P
 ContMDiff (𝓡 2) IC ∞ (fun a=>(f a).val) →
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
     ((chainMap F).f 2).hom c - ((chainMap f).f 2).hom c := by
 letI := capMetric x d (p+1) (Nat.zero_lt_succ p)
 letI := capFilledChartedSpace x d (p+1) (Nat.zero_lt_succ p)
 dsimp only
 intro hfs hf htar hint ε hε
 obtain ⟨η,hη,hηr,H⟩ := actualSphere_small_translation x d (p+1) (Nat.zero_lt_succ p)
   f P U K hU hK hKU b hb hzero r hr hf htar hint ε hε
 refine ⟨η,hη,hηr,?_⟩
 intro v hv
 obtain ⟨F,Q,hcomp,hread,hfix,hsmall⟩ := H v hv
 have hFs := actual_translation_endpoint_smooth x d (p+1) (Nat.zero_lt_succ p)
   f F P U K hU hK hKU b hb hbs r v (hv.trans_le hηr) hfs hf htar
   (fun a ha=>by simpa using hread 1 a ha) (fun a ha=>by simpa using hfix 1 a ha)
 exact ⟨F,Q,hcomp,hread,hfix,hsmall,hFs,
   (smoothPhysicalClass_homotopy x d p f F Q).symm,DG08.actual.originalPrism x d p Q⟩
end KnotHolonomy.ContractRevision20261117.SourceForward0306.DG10R979
