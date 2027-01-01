import Physical720ChainInfimum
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
theorem outgoing720_actual_global_axisDistance (hn : 0<n)
    (g : ∀ _z : CapFilledCarrier x d n,E4 →L[ℝ] E4 →L[ℝ] ℝ)
    (pos : ∀ z v,v≠0 → 0<g z v v)
    (U : TopologicalSpace.Opens (CapFilledCarrier x d n))
    (a b : CapFilledCarrier x d n)
    (ha : a∉range (capBranchInclusion x d n)) (hb : b∉range (capBranchInclusion x d n)) :
    letI := capFilledChartedSpace x d n hn
    letI := capFilledIsManifold x d n hn
    Continuous (fun z : TangentBundle (𝓡∂ 4) (CapFilledCarrier x d n)=>g z.proj z.2 z.2) →
    ambientIntrinsic (𝓡∂ 4) g ((U : Set _) \ range (capBranchInclusion x d n)) a b =
      ambientIntrinsic (𝓡∂ 4) g U a b := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  letI : CompactSpace (CapFilledCarrier x d n) := capFilled_compactSpace x d n hn
  letI : T2Space (CapFilledCarrier x d n) := capFilled_t2Space x d n
  intro cg
  have dense : Dense ((range (capBranchInclusion x d n))ᶜ) := by
    rw [←originalOutgoingPuncture_range_readback x d n]
    exact capCoverInclusion_dense x d n
  apply physical720_chain_infimum (𝓡∂ 4) g pos cg _ dense U
    (fun i=>(originalOutgoingActualCover x d n hn U i : Set _))
    (fun i=>(originalOutgoingActualCover x d n hn U i).isOpen)
    (fun i=>originalOutgoingActualCover_sub x d n hn U i)
    (fun i a b ha hb=>originalOutgoingActualCover_localDeletion x d n hn g U i a b ha hb cg)
    a b ha hb
  intro l path
  apply physicalCoveredChain_indexed (𝓡∂ 4) g
    (fun i=>(originalOutgoingActualCover x d n hn U i : Set _))
  exact actualJoined_to_physicalCoveredChain (𝓡∂ 4) g cg U _
    (fun i=>(originalOutgoingActualCover x d n hn U i).isOpen)
    (fun q hq=>originalOutgoingActualCover_covers x d n hn U q hq) path
#print axioms outgoing720_actual_global_axisDistance
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
