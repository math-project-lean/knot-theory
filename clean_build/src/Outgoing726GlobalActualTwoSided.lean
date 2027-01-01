import Finite726ActualChainTwoSided
import OriginalOutgoingCoverTwoSided
import PhysicalCoveredChainIndexing
import OriginalOutgoingCoverLocalDeletion
import Outgoing719RegularCutpoint
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false
open Set Filter Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts SourceCapBranchedCarrier SourceCapPuncturedDensity
open SourceCapFilledChartedSpace SourceCapFilledSmoothManifold SourceCapFilledCompact SourceCapFilledHausdorff
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
theorem outgoing726_actual_global_twoSided (hn : 0<n)
    (g : ∀ _z : CapFilledCarrier x d n,E4 →L[ℝ] E4 →L[ℝ] ℝ)
    (pos : ∀ z v,v≠0 → 0<g z v v)
    (U : TopologicalSpace.Opens (CapFilledCarrier x d n))
    (a b : CapFilledCarrier x d n)
    (ha : a∉range (capBranchInclusion x d n)) (hb : b∉range (capBranchInclusion x d n)) :
    letI := capFilledChartedSpace x d n hn
    letI := capFilledIsManifold x d n hn
    Continuous (fun z : TangentBundle (𝓡∂ 4) (CapFilledCarrier x d n)=>g z.proj z.2 z.2) →
    ∀ l : ℝ, ambientPathLength (𝓡∂ 4) g U a b l → ∀ ε : ℝ,0<ε →
    ∃ j : ℝ,ambientPathLength (𝓡∂ 4) g ((U : Set _) ∩ (range (capBranchInclusion x d n))ᶜ) a b j ∧ |j-l|<ε := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  letI : CompactSpace (CapFilledCarrier x d n) := capFilled_compactSpace x d n hn
  letI : T2Space (CapFilledCarrier x d n) := capFilled_t2Space x d n
  intro cg l path ε he
  have dense : Dense ((range (capBranchInclusion x d n))ᶜ) := by
    rw [←originalOutgoingPuncture_range_readback x d n]
    exact capCoverInclusion_dense x d n
  let V := fun i => (originalOutgoingActualCover x d n hn U i : Set (CapFilledCarrier x d n))
  have chain := actualJoined_to_physicalCoveredChain (𝓡∂ 4) g cg U V
    (fun i=>(originalOutgoingActualCover x d n hn U i).isOpen)
    (fun q hq=>originalOutgoingActualCover_covers x d n hn U q hq) path
  obtain ⟨N,v,f,L,start,stop,legs,total⟩ := physicalCoveredChain_indexed (𝓡∂ 4) g V chain
  obtain ⟨j,hj,bd⟩ := finite726_axis_chain_twoSided (𝓡∂ 4) g pos cg
    ((range (capBranchInclusion x d n))ᶜ) dense U N v (fun i=>V (f i))
    (fun i=>(originalOutgoingActualCover x d n hn U (f i)).isOpen)
    (fun i=>originalOutgoingActualCover_sub x d n hn U (f i)) L legs
    (by rwa [start]) (by rwa [stop])
    (fun i a b ha hb=>originalOutgoingActualCover_localTwoSided x d n hn g U (f i) a b ha hb cg) ε he
  rw [start,stop] at hj
  rw [total] at bd
  exact ⟨j,hj,bd⟩
#print axioms outgoing726_actual_global_twoSided
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
