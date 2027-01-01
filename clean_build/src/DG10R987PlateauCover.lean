import DG10R979ActualConsumer
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false
open Set Function Metric Filter TopologicalSpace
open scoped ContDiff Topology Manifold unitInterval
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.DG10R987
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts SourceCapBranchedCarrier SourceActualCapInteriorModel SourceCapFilledChartedSpace
open SourceCapFilledSmoothManifold SourceActualCapIntrinsicCollar DG08 DG08.NativeCut CurrentSphereGeometry GC01

open DG10R979 DG10975
theorem actualSphere_chart_plateau_cover
 (x:TargetSpectralPoint) (d:SourceWorkingDisk x) (n:ℕ) (hn:0<n)
 (f:C(Sphere2,ActualCapInterior x d n hn)) :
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
  ∀q,Function.Surjective (parameterLinear (E:=KnotHolonomy.Dots.SharedGeometry.E4) (fun p:T=>b p q)) := by
 classical
 letI := capMetric x d n hn
 letI := capFilledChartedSpace x d n hn
 obtain ⟨r,h,T,δ,hδ,hpos,hcover,hrob⟩ := actualSphere_finite_robust_cover x d n hn f
 have hdis (p:T):Disjoint (ball p.val (3*h p.val))ᶜ (closedBall p.val (2*h p.val)) := by
   apply disjoint_left.mpr
   intro q hq hq'
   apply hq
   exact mem_ball.mpr ((mem_closedBall.mp hq').trans_lt (by linarith [(hpos p).2]))
 have all:=fun p:T=>exists_contMDiffMap_zero_one_of_isClosed (𝓡 2) (n:=⊤)
   (isOpen_ball.isClosed_compl) isClosed_closedBall (hdis p)
 choose b hb0 hb1 hbr using all
 let bc:T→C(Sphere2,ℝ):=fun p=>⟨b p,(b p).contMDiff.continuous⟩
 have one:∀q,∃p:T,bc p q=1 := by
   intro q
   obtain ⟨p,hp,hq⟩ := mem_iUnion₂.mp (hcover (mem_univ q))
   refine ⟨⟨p,hp⟩,hb1 _ ?_⟩
   exact mem_closedBall.mpr ((mem_ball.mp hq).le.trans (by linarith [(hpos p).2]))
 refine ⟨r,h,T,δ,bc,hδ,hpos,?_,hb1,one,fun p=>(b p).contMDiff,hbr,?_,?_,?_,?_⟩
 · intro q
   obtain ⟨p,hp,hq⟩:=mem_iUnion₂.mp (hcover (mem_univ q))
   exact ⟨⟨p,hp⟩,hq⟩
 · intro p q hq
   exact hb0 p (fun hb=>hq (mem_closedBall.mpr (mem_ball.mp hb).le))
 · intro p q hq
   exact mem_ball.mpr ((mem_closedBall.mp hq).trans_lt (by linarith [(hpos p).2]))
 · intro p
   exact hrob p p.property
 · intro q
   obtain ⟨p,hp⟩:=one q
   apply bumpParameter_onto (j:=p)
   rw [hp]
   norm_num
end KnotHolonomy.ContractRevision20261117.SourceForward0306.DG10R987
