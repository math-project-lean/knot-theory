import DG10R990CompactCoordinates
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

def restrictedSourcePairChart (a b:Sphere2) (O:Set (Sphere2×Sphere2)) (hO:IsOpen O) :
 OpenPartialHomeomorph (Sphere2×Sphere2) E4 := (sourcePairChart a b).restrOpen O hO

theorem restrictedSourcePairChart_source (a b:Sphere2) (O:Set (Sphere2×Sphere2)) (hO:IsOpen O) :
 (restrictedSourcePairChart a b O hO).source=(sourcePairChart a b).source∩O := rfl

theorem restrictedSourcePairChart_inverse_smooth
 (a b:Sphere2) (O:Set (Sphere2×Sphere2)) (hO:IsOpen O) :
 let e:=restrictedSourcePairChart a b O hO
 ContMDiffOn 𝓘(ℝ,E4) (𝓡 2) ∞ (fun z=>(e.symm z).1) e.target ∧
 ContMDiffOn 𝓘(ℝ,E4) (𝓡 2) ∞ (fun z=>(e.symm z).2) e.target := by
 exact ⟨(sourcePairChart_inverse_smooth a b).1.mono (fun _ hz=>hz.1),
   (sourcePairChart_inverse_smooth a b).2.mono (fun _ hz=>hz.1)⟩

theorem restricted_compact_source_coordinates
 (a b:Sphere2) (O:Set (Sphere2×Sphere2)) (hO:IsOpen O)
 (K:Set (Sphere2×Sphere2)) (hK:IsCompact K)
 (hsource:K⊆(chartAt (ModelProd E2 E2) (a,b)).source) (hKO:K⊆O) :
 let e:=restrictedSourcePairChart a b O hO
 IsCompact (e '' K) ∧ e '' K⊆e.target ∧
 (∀z∈e.target,e.symm z∈O) ∧
 (∀z∈K,e.symm (e z)=z) := by
 dsimp only
 have hs:K⊆(restrictedSourcePairChart a b O hO).source := by
   rw [restrictedSourcePairChart_source,sourcePairChart_original_product_source]
   exact fun _ hz=>⟨hsource hz,hKO hz⟩
 refine ⟨hK.image_of_continuousOn ((restrictedSourcePairChart a b O hO).continuousOn.mono hs),?_,?_,?_⟩
 · rintro z ⟨q,hq,rfl⟩
   exact (restrictedSourcePairChart a b O hO).map_source (hs hq)
 · intro z hz
   exact ((restrictedSourcePairChart a b O hO).map_target hz).2
 · intro z hz
   exact (restrictedSourcePairChart a b O hO).left_inv (hs hz)
end KnotHolonomy.ContractRevision20261117.SourceForward0306.DG10R990
