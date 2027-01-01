import DG10R991LabelledCores
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false
open Set Function Metric Filter TopologicalSpace
open scoped ContDiff Topology Manifold unitInterval
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.DG10R991
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts SourceCapBranchedCarrier SourceActualCapInteriorModel SourceCapFilledChartedSpace
open SourceCapFilledSmoothManifold SourceActualCapIntrinsicCollar DG08 DG08.NativeCut CurrentSphereGeometry GC01

open DG10R979 DG10975
theorem actual_labelled_plateau_cover
 (x:TargetSpectralPoint) (d:SourceWorkingDisk x) (n:ℕ) (hn:0<n)
 (f g:C(Sphere2,ActualCapInterior x d n hn)) :
 letI := capMetric x d n hn
 letI := capFilledChartedSpace x d n hn
 let IC := modelWithCornersEuclideanHalfSpace 4
 ∃r h:Sphere2→ℝ, ∃T:Finset Sphere2, ∃δ:ℝ, ∃b:T→C(Sphere2,ℝ),
  0<δ ∧ (∀p,0<r p ∧ 0<h p) ∧
  (∀q,∃p:T,q∈ball p.val (h p.val)) ∧
  (∀p:T,∀q∈closedBall p.val (2*h p.val),b p q=1) ∧
  (∀q,∃p:T,b p q=1) ∧
  (∀p:T,ContMDiff (𝓡 2) 𝓘(ℝ,ℝ) ∞ (b p)) ∧
  (∀p:T,∀q,b p q∈Icc (0:ℝ) 1) ∧
  (∀p:T,∀q,q∉closedBall p.val (3*h p.val)→b p q=0) ∧
  (∀p:T,closedBall p.val (3*h p.val)⊆ball p.val (4*h p.val)) ∧
  (∀p:T,
   closedBall (extChartAt IC (f p).val (f p).val) (r p) ⊆ (extChartAt IC (f p).val).target ∧
   (∀z∈closedBall (extChartAt IC (f p).val (f p).val) (r p),
      (extChartAt IC (f p).val).symm z ∉ actualBoundary x d n hn) ∧
   ∀a∈ball p.val (4*h p.val),∀z:CapFilledCarrier x d n,dist z (f a).val<δ →
     z∈(extChartAt IC (f p).val).source ∧
     extChartAt IC (f p).val z∈ball (extChartAt IC (f p).val (f p).val) (r p/2)) ∧
  (∀q,Function.Surjective (parameterLinear (E:=KnotHolonomy.Dots.SharedGeometry.E4) (fun p:T=>b p q))) ∧
  let Z:Set (Sphere2×Sphere2):={z | (f z.1).val=(g z.2).val}
  ∃label:Z→T,∃A:Finset Z,∃ρ:Z→ℝ,(∀z,0<ρ z) ∧
  Z⊆⋃t∈A,ball t.val (ρ t) ∧
  ∀t∈A,closedBall t.val (2*ρ t)⊆
  (chartAt (ModelProd (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))) t.val).source ∩
  {z:Sphere2×Sphere2 | z.1∈ball (label t).val (2*h (label t).val) ∧
    (f z.1).val∈(chartAt (EuclideanHalfSpace 4) (f (label t)).val).source ∧
    (g z.2).val∈(chartAt (EuclideanHalfSpace 4) (f (label t)).val).source} := by
 classical
 letI := capMetric x d n hn
 letI := capFilledChartedSpace x d n hn
 obtain ⟨r,h,T,δ,b,hδ,hpos,hcover,hunit,hone,hsmooth,hrange,hzero,hKU,hrob,honto⟩:=
   DG10R987.actualSphere_chart_plateau_cover x d n hn f
 refine ⟨r,h,T,δ,b,hδ,hpos,hcover,hunit,hone,hsmooth,hrange,hzero,hKU,hrob,honto,?_⟩
 apply actual_labelled_pair_cores x d n hn f g (fun i:T=>i.val) (fun i:T=>h i.val)
   (fun i=>(hpos i).2) hcover
 intro i a ha
 have h4:a∈ball i.val (4*h i.val):=mem_ball.mpr
   ((mem_ball.mp ha).trans (by linarith [(hpos i).2]))
 have hh:=(hrob i).2.2 a h4 (f a).val (by simpa using hδ)
 simpa only [extChartAt_source] using hh.1
end KnotHolonomy.ContractRevision20261117.SourceForward0306.DG10R991
