import DG10R990RestrictedChart
noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
open Set Function Metric Filter TopologicalSpace
open scoped ContDiff Topology Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.DG10R990
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts SourceCapBranchedCarrier SourceActualCapInteriorModel SourceCapFilledChartedSpace
open SourceCapFilledSmoothManifold SourceActualCapIntrinsicCollar DG08 DG08.NativeCut CurrentSphereGeometry GC01
open DG10R986 DG10R987
open KnotHolonomy.Dots.SharedGeometry

theorem actual_finite_collision_windows
 (x:TargetSpectralPoint) (d:SourceWorkingDisk x) (n:ℕ) (hn:0<n)
 (f g:C(Sphere2,ActualCapInterior x d n hn)) :
 letI := capFilledChartedSpace x d n hn
 let Z:Set (Sphere2×Sphere2):={z | (f z.1).val=(g z.2).val}
 ∃T:Finset Z,∃ρ:Z→ℝ,(∀z,0<ρ z) ∧
 Z⊆⋃t∈T,ball t.val (ρ t) ∧
 ∀t∈T,∃e:OpenPartialHomeomorph (Sphere2×Sphere2) E4,
 closedBall t.val (2*ρ t)⊆e.source ∧
 IsCompact (e '' closedBall t.val (2*ρ t)) ∧
 e '' closedBall t.val (2*ρ t)⊆e.target ∧
 ContMDiffOn 𝓘(ℝ,E4) (𝓡 2) ∞ (fun z=>(e.symm z).1) e.target ∧
 ContMDiffOn 𝓘(ℝ,E4) (𝓡 2) ∞ (fun z=>(e.symm z).2) e.target ∧
 (∀z∈closedBall t.val (2*ρ t),e.symm (e z)=z) ∧
 (∀z∈e.target,
   (f (e.symm z).1).val∈(chartAt (EuclideanHalfSpace 4) (f t.val.1).val).source ∧
   (g (e.symm z).2).val∈(chartAt (EuclideanHalfSpace 4) (f t.val.1).val).source) := by
 classical
 letI := capFilledChartedSpace x d n hn
 dsimp only
 obtain ⟨T,ρ,hρ,hcover,hcores⟩:=actual_collision_source_target_cores x d n hn f g
 refine ⟨T,ρ,hρ,hcover,?_⟩
 intro t ht
 let O:Set (Sphere2×Sphere2):={z |
   (f z.1).val∈(chartAt (EuclideanHalfSpace 4) (f t.val.1).val).source ∧
   (g z.2).val∈(chartAt (EuclideanHalfSpace 4) (f t.val.1).val).source}
 have ho:IsOpen O:=
   (((chartAt (EuclideanHalfSpace 4) (f t.val.1).val).open_source.preimage
      (continuous_subtype_val.comp (f.continuous.comp continuous_fst))).inter
    ((chartAt (EuclideanHalfSpace 4) (f t.val.1).val).open_source.preimage
      (continuous_subtype_val.comp (g.continuous.comp continuous_snd))))
 have hc:IsCompact (closedBall t.val (2*ρ t)):=isClosed_closedBall.isCompact
 have hs:closedBall t.val (2*ρ t)⊆(chartAt (ModelProd E2 E2) t.val).source :=
   fun _ hz=>(hcores t ht hz).1
 have hO:closedBall t.val (2*ρ t)⊆O:=fun _ hz=>(hcores t ht hz).2
 obtain ⟨hcompact,hsub,hinv,hread⟩:=restricted_compact_source_coordinates t.val.1 t.val.2 O ho _ hc hs hO
 refine ⟨restrictedSourcePairChart t.val.1 t.val.2 O ho,?_,hcompact,hsub,
   (restrictedSourcePairChart_inverse_smooth _ _ _ _).1,
   (restrictedSourcePairChart_inverse_smooth _ _ _ _).2,hread,hinv⟩
 rw [restrictedSourcePairChart_source,sourcePairChart_original_product_source]
 exact fun _ hz=>⟨hs hz,hO hz⟩
end KnotHolonomy.ContractRevision20261117.SourceForward0306.DG10R990
