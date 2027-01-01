import DG10R991ActualSchedule
import DG10R991FixedFutureControl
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

open DG10R979 DG10975 DG10R990 DG08961 MP01Port MP01Physical
def ActualSeededSchedule
 (x:TargetSpectralPoint) (d:SourceWorkingDisk x) (n:ℕ) (hn:0<n)
 (f g:C(Sphere2,ActualCapInterior x d n hn)) : Prop :=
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
    (g (e.symm z).2).val∈(chartAt (EuclideanHalfSpace 4) (f (label t)).val).source

theorem original_family_actual_seeded_schedule
 (x:TargetSpectralPoint) (d:SourceWorkingDisk x) (p:ℕ)
 (w:ℝ) (hw:0<w) (h:w<capCollarWidth x d) :
 letI := capFilledChartedSpace x d (p+1) (Nat.zero_lt_succ p)
 ∃g:Fin (p+1)→Fin 2→C(Sphere2,ActualCapInterior x d (p+1) (Nat.zero_lt_succ p)),
 (∀j i,smoothPhysicalClass x d p (g j i)=actualAdjacentMembrane x d p j i) ∧
 (∀j i,ContMDiff (𝓡 2) (modelWithCornersEuclideanHalfSpace 4) ∞ (fun a=>(g j i a).val)) ∧
 ∀j i k l,ActualSeededSchedule x d (p+1) (Nat.zero_lt_succ p) (g j i) (g k l) := by
 classical
 letI := capFilledChartedSpace x d (p+1) (Nat.zero_lt_succ p)
 have all:=fun j i=>DG08.actual.originalSmooth x d p w hw h j i
 choose g Q hg hcomp hfix hclass using all
 exact ⟨g,hclass,hg,fun j i k l=>actual_labelled_window_schedule x d (p+1) (Nat.zero_lt_succ p) (g j i) (g k l)⟩
end KnotHolonomy.ContractRevision20261117.SourceForward0306.DG10R991
