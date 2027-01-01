import DG10R990SourceChart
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

theorem actual_compact_source_coordinates
 (a b:Sphere2) (K:Set (Sphere2×Sphere2)) (hK:IsCompact K)
 (hsource:K⊆(chartAt (ModelProd E2 E2) (a,b)).source) :
 let e:=sourcePairChart a b
 IsCompact (e '' K) ∧ e '' K⊆e.target ∧
 (∀z∈e '' K,e.symm z∈K) ∧
 (∀z∈K,e.symm (e z)=z) ∧
 ContMDiffOn 𝓘(ℝ,E4) (𝓡 2) ∞ (fun z=>(e.symm z).1) e.target ∧
 ContMDiffOn 𝓘(ℝ,E4) (𝓡 2) ∞ (fun z=>(e.symm z).2) e.target := by
 dsimp only
 have hs:K⊆(sourcePairChart a b).source := by
   rw [sourcePairChart_original_product_source]; exact hsource
 refine ⟨hK.image_of_continuousOn ((sourcePairChart a b).continuousOn.mono hs),?_,?_,?_,
   (sourcePairChart_inverse_smooth a b).1,(sourcePairChart_inverse_smooth a b).2⟩
 · rintro z ⟨q,hq,rfl⟩
   exact (sourcePairChart a b).map_source (hs hq)
 · rintro z ⟨q,hq,rfl⟩
   simpa only [(sourcePairChart a b).left_inv (hs hq)] using hq
 · intro z hz
   exact (sourcePairChart a b).left_inv (hs hz)
end KnotHolonomy.ContractRevision20261117.SourceForward0306.DG10R990
