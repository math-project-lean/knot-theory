import DG10R989ActualSeeds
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

theorem actual_seeded_cover_stability
 (x:TargetSpectralPoint) (d:SourceWorkingDisk x) (n:ℕ) (hn:0<n)
 (f g:C(Sphere2,ActualCapInterior x d n hn))
 (F:E4→C(Sphere2,ActualCapInterior x d n hn)) (hbase:F 0=f)
 (V:Set E4) (hV:IsOpen V) (h0:(0:E4)∈V) :
 letI := capFilledChartedSpace x d n hn
 let Z:Set (Sphere2×Sphere2):={z | (f z.1).val=(g z.2).val}
 ContMDiffOn ((𝓘(ℝ,E4)).prod (𝓡 2)) (modelWithCornersEuclideanHalfSpace 4) ∞
   (fun z:E4×Sphere2=>(F z.1 z.2).val) (V×ˢ univ) →
 ∃T:Finset Z,∃ρ:Z→ℝ,(∀z,0<ρ z) ∧
 Z⊆⋃t∈T,ball t.val (ρ t) ∧
 ∃η:ℝ,0<η ∧ ∀v,‖v‖<η→
 (∀t∈T,∀a∈Prod.fst '' closedBall t.val (2*ρ t),
   (F v a).val∈(chartAt (EuclideanHalfSpace 4) (f t.val.1).val).source) ∧
 {z:Sphere2×Sphere2 | (F v z.1).val=(g z.2).val}⊆⋃t∈T,ball t.val (ρ t) := by
 classical
 letI := capFilledChartedSpace x d n hn
 dsimp only
 intro hjoint
 obtain ⟨T,ρ,hρ,hcover,hcores⟩:=actual_compact_enlarged_projection_seeds x d n hn f g
 have htube (t:T):∃η:ℝ,0<η ∧ ∀v,‖v‖<η→∀a∈Prod.fst '' closedBall t.val.val (2*ρ t.val),
   (F v a).val∈(chartAt (EuclideanHalfSpace 4) (f t.val.val.1).val).source := by
   apply compact_image_open_parameter_tube (fun z:E4×Sphere2=>(F z.1 z.2).val)
     V hV h0 hjoint.continuousOn _ (hcores t.val t.property).1 _
     (chartAt (EuclideanHalfSpace 4) (f t.val.val.1).val).open_source
   simpa only [hbase] using (hcores t.val t.property).2.2.1
 choose r hr hs using htube
 obtain ⟨η,hη,hηr⟩:=finitePatch_common_buffer Finset.univ r hr
 let O:Set (Sphere2×Sphere2):=⋃t∈T,ball t.val (ρ t)
 have ho:IsOpen O:=isOpen_iUnion (fun _=>isOpen_iUnion (fun _=>isOpen_ball))
 have hc:IsCompact Oᶜ:=ho.isClosed_compl.isCompact
 have hne:∀z∈Oᶜ,(f z.1).val≠(g z.2).val := by
   intro z hz he
   exact hz (hcover he)
 obtain ⟨ηs,hηs,hsep⟩:=actual_compact_complement_stability x d n hn f g F hbase V hV h0 Oᶜ hc hne hjoint
 refine ⟨T,ρ,hρ,hcover,min η ηs,lt_min hη hηs,?_⟩
 intro v hv
 constructor
 · intro t ht
   exact hs ⟨t,ht⟩ v ((hv.trans_le (min_le_left _ _)).trans_le (hηr ⟨t,ht⟩ (Finset.mem_univ _)))
 · intro z hz
   by_contra hh
   exact hsep v (hv.trans_le (min_le_right _ _)) z hh hz
end KnotHolonomy.ContractRevision20261117.SourceForward0306.DG10R989
