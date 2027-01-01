import DG10R986ActualCompact
import DG10R987PlateauCover
noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
open Set Function Metric Filter TopologicalSpace
open scoped ContDiff Topology Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.DG10R987
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts SourceCapBranchedCarrier SourceActualCapInteriorModel SourceCapFilledChartedSpace
open SourceCapFilledSmoothManifold SourceActualCapIntrinsicCollar DG08 DG08.NativeCut CurrentSphereGeometry GC01
open DG10R986

theorem actual_collision_source_target_cores
 (x:TargetSpectralPoint) (d:SourceWorkingDisk x) (n:ℕ) (hn:0<n)
 (f g:C(Sphere2,ActualCapInterior x d n hn)) :
 letI := capFilledChartedSpace x d n hn
 let E2:=EuclideanSpace ℝ (Fin 2)
 let Z:Set (Sphere2×Sphere2):={z | (f z.1).val=(g z.2).val}
 ∃T:Finset Z,∃ρ:Z→ℝ,(∀z,0<ρ z) ∧
 Z⊆⋃t∈T,ball t.val (ρ t) ∧
 ∀t∈T,closedBall t.val (2*ρ t)⊆
   (chartAt (ModelProd E2 E2) t.val).source ∩
   {z:Sphere2×Sphere2 |
    (f z.1).val∈(chartAt (EuclideanHalfSpace 4) (f t.val.1).val).source ∧
    (g z.2).val∈(chartAt (EuclideanHalfSpace 4) (f t.val.1).val).source} := by
 classical
 letI := capFilledChartedSpace x d n hn
 dsimp only
 let E2:=EuclideanSpace ℝ (Fin 2)
 let Z:Set (Sphere2×Sphere2):={z | (f z.1).val=(g z.2).val}
 let O:Z→Set (Sphere2×Sphere2):=fun t=>
   (chartAt (ModelProd E2 E2) t.val).source ∩
   {z:Sphere2×Sphere2 |
    (f z.1).val∈(chartAt (EuclideanHalfSpace 4) (f t.val.1).val).source ∧
    (g z.2).val∈(chartAt (EuclideanHalfSpace 4) (f t.val.1).val).source}
 have ho:∀t,IsOpen (O t) := by
   intro t
   exact (chartAt (ModelProd E2 E2) t.val).open_source.inter
     (((chartAt (EuclideanHalfSpace 4) (f t.val.1).val).open_source.preimage
       (continuous_subtype_val.comp (f.continuous.comp continuous_fst))).inter
      ((chartAt (EuclideanHalfSpace 4) (f t.val.1).val).open_source.preimage
       (continuous_subtype_val.comp (g.continuous.comp continuous_snd))))
 have hcenter:∀t:Z,t.val∈O t := by
   intro t
   refine ⟨mem_chart_source (ModelProd E2 E2) t.val,mem_chart_source (EuclideanHalfSpace 4) (f t.val.1).val,?_⟩
   rw [←t.property]
   exact mem_chart_source (EuclideanHalfSpace 4) (f t.val.1).val
 have hs:∀t:Z,∃r:ℝ,0<r ∧ ball t.val r⊆O t :=
   fun t=>Metric.mem_nhds_iff.mp ((ho t).mem_nhds (hcenter t))
 choose r hr hball using hs
 let ρ:Z→ℝ:=fun t=>r t/3
 have hρ:∀t,0<ρ t:=fun t=>div_pos (hr t) (by norm_num)
 obtain ⟨T,hcover⟩:=(actual_full_collision_compact x d n hn f g).elim_finite_subcover
   (fun t:Z=>ball t.val (ρ t)) (fun _=>isOpen_ball)
   (fun z hz=>mem_iUnion.mpr ⟨⟨z,hz⟩,mem_ball_self (hρ ⟨z,hz⟩)⟩)
 refine ⟨T,ρ,hρ,hcover,?_⟩
 intro t _ z hz
 apply hball t
 apply mem_ball.mpr
 have hh:=mem_closedBall.mp hz
 dsimp [ρ] at hh
 linarith [hr t]
end KnotHolonomy.ContractRevision20261117.SourceForward0306.DG10R987
