import DG10R991ActualPlateaux
import DG10R991LabelledWindow
import DG10R991SupportMargin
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

open DG10R979 DG10975 DG10R990
theorem actual_labelled_window_schedule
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
  (∀t∈A,closedBall t.val (2*ρ t)⊆
  (chartAt (ModelProd (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))) t.val).source ∩
  {z:Sphere2×Sphere2 | z.1∈ball (label t).val (2*h (label t).val) ∧
    (f z.1).val∈(chartAt (EuclideanHalfSpace 4) (f (label t)).val).source ∧
    (g z.2).val∈(chartAt (EuclideanHalfSpace 4) (f (label t)).val).source}) ∧
  (∀p:T,IsCompact (closedBall p.val (7*h p.val/2)) ∧
    closedBall p.val (3*h p.val)⊆ball p.val (7*h p.val/2) ∧
    ∀a∈closedBall p.val (7*h p.val/2),(f a).val∈chartMargin x d n hn (f p).val (r p)) ∧
  ∀t∈A,∃e:OpenPartialHomeomorph (Sphere2×Sphere2) KnotHolonomy.Dots.SharedGeometry.E4,
   closedBall t.val (2*ρ t)⊆e.source ∧
   IsCompact (e '' closedBall t.val (2*ρ t)) ∧ e '' closedBall t.val (2*ρ t)⊆e.target ∧
   ContMDiffOn 𝓘(ℝ,KnotHolonomy.Dots.SharedGeometry.E4) (𝓡 2) ∞ (fun z=>(e.symm z).1) e.target ∧
   ContMDiffOn 𝓘(ℝ,KnotHolonomy.Dots.SharedGeometry.E4) (𝓡 2) ∞ (fun z=>(e.symm z).2) e.target ∧
   (∀z∈closedBall t.val (2*ρ t),e.symm (e z)=z) ∧
   ∀z∈e.target,(e.symm z).1∈ball (label t).val (2*h (label t).val) ∧ b (label t) (e.symm z).1=1 ∧
    (f (e.symm z).1).val∈(chartAt (EuclideanHalfSpace 4) (f (label t)).val).source ∧
    (g (e.symm z).2).val∈(chartAt (EuclideanHalfSpace 4) (f (label t)).val).source := by
 classical
 letI := capMetric x d n hn
 letI := capFilledChartedSpace x d n hn
 obtain ⟨r,h,T,δ,b,hδ,hpos,hcover,hunit,hone,hsmooth,hrange,hzero,hKU,hrob,honto,label,A,ρ,hρ,hcov,hcores⟩:=
   actual_labelled_plateau_cover x d n hn f g
 refine ⟨r,h,T,δ,b,hδ,hpos,hcover,hunit,hone,hsmooth,hrange,hzero,hKU,hrob,honto,label,A,ρ,hρ,hcov,hcores,?_,?_⟩
 · intro p
   have hh:=compact_support_seven_halves p.val (h p) (hpos p).2
   refine ⟨hh.1,hh.2.1,?_⟩
   apply actual_compact_support_margin x d n hn f p.val (h p) (r p) (hpos p).2
   intro a ha
   exact (hrob p).2.2 a ha (f a).val (by simpa using hδ)
 · intro t ht
   apply actual_labelled_core_window x d n hn f g t.val.1 t.val.2 (label t).val
     (h (label t)) (b (label t)) (hunit (label t)) _ isClosed_closedBall.isCompact
     (fun _ hz=>(hcores t ht hz).1)
   exact fun _ hz=>(hcores t ht hz).2
end KnotHolonomy.ContractRevision20261117.SourceForward0306.DG10R991
