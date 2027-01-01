import DG10R990ActualWindows
noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
open Set Function Metric Filter TopologicalSpace
open scoped ContDiff Topology Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.DG10R991
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts SourceCapBranchedCarrier SourceActualCapInteriorModel SourceCapFilledChartedSpace
open SourceCapFilledSmoothManifold SourceActualCapIntrinsicCollar DG08 DG08.NativeCut CurrentSphereGeometry GC01
open DG10R986 DG10R987
open KnotHolonomy.Dots.SharedGeometry

theorem actual_labelled_pair_cores
 (x:TargetSpectralPoint) (d:SourceWorkingDisk x) (n:ℕ) (hn:0<n)
 (f g:C(Sphere2,ActualCapInterior x d n hn))
 {ι:Type*} (P:ι→Sphere2) (h:ι→ℝ) (hh:∀i,0<h i)
 (cover:∀a,∃i,a∈ball (P i) (h i)) :
 letI := capFilledChartedSpace x d n hn
 (∀i a,a∈ball (P i) (2*h i)→(f a).val∈(chartAt (EuclideanHalfSpace 4) (f (P i)).val).source) →
 let Z:Set (Sphere2×Sphere2):={z | (f z.1).val=(g z.2).val}
 ∃label:Z→ι,∃T:Finset Z,∃ρ:Z→ℝ,(∀z,0<ρ z) ∧
 Z⊆⋃t∈T,ball t.val (ρ t) ∧
 ∀t∈T,closedBall t.val (2*ρ t)⊆
 (chartAt (ModelProd (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))) t.val).source ∩
 {z:Sphere2×Sphere2 | z.1∈ball (P (label t)) (2*h (label t)) ∧
   (f z.1).val∈(chartAt (EuclideanHalfSpace 4) (f (P (label t))).val).source ∧
   (g z.2).val∈(chartAt (EuclideanHalfSpace 4) (f (P (label t))).val).source} := by
 classical
 letI := capFilledChartedSpace x d n hn
 intro hf
 let Z:Set (Sphere2×Sphere2):={z | (f z.1).val=(g z.2).val}
 choose label hlabel using (fun z:Z=>cover z.val.1)
 let O:Z→Set (Sphere2×Sphere2):=fun t=>
   (chartAt (ModelProd (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))) t.val).source ∩
   {z:Sphere2×Sphere2 | z.1∈ball (P (label t)) (2*h (label t)) ∧
     (f z.1).val∈(chartAt (EuclideanHalfSpace 4) (f (P (label t))).val).source ∧
     (g z.2).val∈(chartAt (EuclideanHalfSpace 4) (f (P (label t))).val).source}
 have ho:∀t,IsOpen (O t):=fun t=>
   (chartAt (ModelProd (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))) t.val).open_source.inter
    ((isOpen_ball.preimage continuous_fst).inter
      (((chartAt (EuclideanHalfSpace 4) (f (P (label t))).val).open_source.preimage
        (continuous_subtype_val.comp (f.continuous.comp continuous_fst))).inter
       ((chartAt (EuclideanHalfSpace 4) (f (P (label t))).val).open_source.preimage
        (continuous_subtype_val.comp (g.continuous.comp continuous_snd)))))
 have hcenter:∀t:Z,t.val∈O t := by
   intro t
   have hp:t.val.1∈ball (P (label t)) (2*h (label t)):=
     mem_ball.mpr ((mem_ball.mp (hlabel t)).trans (by linarith [hh (label t)]))
   refine ⟨mem_chart_source _ t.val,hp,hf _ _ hp,?_⟩
   rw [←t.property]
   exact hf _ _ hp
 have hs:∀t:Z,∃r:ℝ,0<r ∧ ball t.val r⊆O t:=
   fun t=>Metric.mem_nhds_iff.mp ((ho t).mem_nhds (hcenter t))
 choose r hr hball using hs
 let ρ:Z→ℝ:=fun t=>r t/3
 have hρ:∀t,0<ρ t:=fun t=>div_pos (hr t) (by norm_num)
 obtain ⟨T,hcov⟩:=(actual_full_collision_compact x d n hn f g).elim_finite_subcover
   (fun t:Z=>ball t.val (ρ t)) (fun _=>isOpen_ball)
   (fun z hz=>mem_iUnion.mpr ⟨⟨z,hz⟩,mem_ball_self (hρ ⟨z,hz⟩)⟩)
 refine ⟨label,T,ρ,hρ,hcov,?_⟩
 intro t _ z hz
 apply hball t
 apply mem_ball.mpr
 have hb:=mem_closedBall.mp hz
 dsimp [ρ] at hb
 linarith [hr t]
end KnotHolonomy.ContractRevision20261117.SourceForward0306.DG10R991
