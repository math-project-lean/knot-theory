import DG10R985SameFamily
noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
open Set Function Metric Filter TopologicalSpace
open scoped ContDiff Topology Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.DG10R986
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts SourceCapBranchedCarrier SourceActualCapInteriorModel SourceCapFilledChartedSpace
open SourceCapFilledSmoothManifold SourceActualCapIntrinsicCollar DG08 DG08.NativeCut CurrentSphereGeometry GC01
open DG10975

theorem actual_full_collision_compact
 (x:TargetSpectralPoint) (d:SourceWorkingDisk x) (n:ℕ) (hn:0<n)
 (f g:C(Sphere2,ActualCapInterior x d n hn)) :
 IsCompact {z:Sphere2×Sphere2 | (f z.1).val=(g z.2).val} := by
 letI : T2Space (CapFilledCarrier x d n) := SourceCapFilledHausdorff.capFilled_t2Space x d n
 exact (isClosed_eq (continuous_subtype_val.comp (f.continuous.comp continuous_fst))
   (continuous_subtype_val.comp (g.continuous.comp continuous_snd))).isCompact

theorem actual_full_collision_confined
 (x:TargetSpectralPoint) (d:SourceWorkingDisk x) (n:ℕ) (hn:0<n)
 (f g:C(Sphere2,ActualCapInterior x d n hn))
 (O:Set (Sphere2×Sphere2)) (hO:IsOpen O)
 (hZO:{z:Sphere2×Sphere2 | (f z.1).val=(g z.2).val}⊆O) :
 letI := capMetric x d n hn
 ∃δ:ℝ,0<δ ∧ ∀f' g':Sphere2→CapFilledCarrier x d n,
 (∀a,dist (f' a) (f a).val<δ) → (∀a,dist (g' a) (g a).val<δ) →
 {z:Sphere2×Sphere2 | f' z.1=g' z.2}⊆O := by
 letI := capMetric x d n hn
 obtain ⟨δ,hδ,H⟩:=actualCap_compact_pair_open x d n hn f g Oᶜ hO.isClosed_compl.isCompact
   (fun z hz he=>hz (hZO he))
 refine ⟨δ,hδ,?_⟩
 intro f' g' hf hg z hz
 by_contra hzo
 exact H f' g' (fun z _=>hf z.1) (fun z _=>hg z.2) z hzo hz

theorem actual_full_collision_finite_chart_cover
 (x:TargetSpectralPoint) (d:SourceWorkingDisk x) (n:ℕ) (hn:0<n)
 (f g:C(Sphere2,ActualCapInterior x d n hn)) :
 letI := capFilledChartedSpace x d n hn
 let Z: Set (Sphere2×Sphere2):={z | (f z.1).val=(g z.2).val}
 ∃T:Finset Z, Z⊆⋃t∈T,
 {z:Sphere2×Sphere2 |
 (f z.1).val∈(chartAt (EuclideanHalfSpace 4) (f t.val.1).val).source ∧
 (g z.2).val∈(chartAt (EuclideanHalfSpace 4) (f t.val.1).val).source} := by
 classical
 letI := capFilledChartedSpace x d n hn
 dsimp only
 let Z:Set (Sphere2×Sphere2):={z | (f z.1).val=(g z.2).val}
 let O:Z→Set (Sphere2×Sphere2):=fun t=>{z |
   (f z.1).val∈(chartAt (EuclideanHalfSpace 4) (f t.val.1).val).source ∧
   (g z.2).val∈(chartAt (EuclideanHalfSpace 4) (f t.val.1).val).source}
 have ho:∀t,IsOpen (O t) := by
   intro t
   exact ((chartAt (EuclideanHalfSpace 4) (f t.val.1).val).open_source.preimage
     (continuous_subtype_val.comp (f.continuous.comp continuous_fst))).inter
     ((chartAt (EuclideanHalfSpace 4) (f t.val.1).val).open_source.preimage
     (continuous_subtype_val.comp (g.continuous.comp continuous_snd)))
 have hcover:Z⊆⋃t,O t := by
   intro z hz
   apply mem_iUnion.mpr
   refine ⟨⟨z,hz⟩,?_,?_⟩
   · exact mem_chart_source (EuclideanHalfSpace 4) (f z.1).val
   · change (g z.2).val∈(chartAt (EuclideanHalfSpace 4) (f z.1).val).source
     rw [←hz]
     exact mem_chart_source (EuclideanHalfSpace 4) (f z.1).val
 exact (actual_full_collision_compact x d n hn f g).elim_finite_subcover O ho hcover
end KnotHolonomy.ContractRevision20261117.SourceForward0306.DG10R986
