import DG10R987ActualPairCores
import DG10R989ActualMargins
noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
open Set Function Metric Filter TopologicalSpace
open scoped ContDiff Topology Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.DG10R989
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts SourceCapBranchedCarrier SourceActualCapInteriorModel SourceCapFilledChartedSpace
open SourceCapFilledSmoothManifold SourceActualCapIntrinsicCollar DG08 DG08.NativeCut CurrentSphereGeometry GC01
open DG10R986 DG10R987
open KnotHolonomy.Dots.SharedGeometry

theorem actual_compact_enlarged_projection_seeds
 (x:TargetSpectralPoint) (d:SourceWorkingDisk x) (n:ℕ) (hn:0<n)
 (f g:C(Sphere2,ActualCapInterior x d n hn)) :
 letI := capFilledChartedSpace x d n hn
 let Z:Set (Sphere2×Sphere2):={z | (f z.1).val=(g z.2).val}
 ∃T:Finset Z,∃ρ:Z→ℝ,(∀z,0<ρ z) ∧
 Z⊆⋃t∈T,ball t.val (ρ t) ∧
 ∀t∈T,
 IsCompact (Prod.fst '' closedBall t.val (2*ρ t)) ∧
 IsCompact (Prod.snd '' closedBall t.val (2*ρ t)) ∧
 (∀a∈Prod.fst '' closedBall t.val (2*ρ t),
   (f a).val∈(chartAt (EuclideanHalfSpace 4) (f t.val.1).val).source) ∧
 (∀a∈Prod.snd '' closedBall t.val (2*ρ t),
   (g a).val∈(chartAt (EuclideanHalfSpace 4) (f t.val.1).val).source) ∧
 closedBall t.val (2*ρ t)⊆
   (chartAt (ModelProd (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))) t.val).source := by
 classical
 letI := capFilledChartedSpace x d n hn
 obtain ⟨T,ρ,hρ,hcover,hcore⟩:=actual_collision_source_target_cores x d n hn f g
 refine ⟨T,ρ,hρ,hcover,?_⟩
 intro t ht
 have hc:IsCompact (closedBall t.val (2*ρ t)):=isClosed_closedBall.isCompact
 refine ⟨hc.image continuous_fst,hc.image continuous_snd,?_,?_,?_⟩
 · rintro a ⟨z,hz,rfl⟩
   exact (hcore t ht hz).2.1
 · rintro a ⟨z,hz,rfl⟩
   exact (hcore t ht hz).2.2
 · intro z hz
   exact (hcore t ht hz).1
end KnotHolonomy.ContractRevision20261117.SourceForward0306.DG10R989
