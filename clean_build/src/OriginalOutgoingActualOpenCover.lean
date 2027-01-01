import OriginalOutgoingNormalPacket
import OriginalOutgoingCoverDomainReadback
noncomputable section
set_option autoImplicit false
open Set
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109
open SourceActualCapNormalCharts SourceEndpointContracts SourceCapBranchedCarrier SourceCapFilledTubeDiffeomorph
open SourceCapFilledChartEmbedding
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
def originalOutgoingActualCover (U : TopologicalSpace.Opens (CapFilledCarrier x d n)) :
    Unit ⊕ CapSurface x → TopologicalSpace.Opens (CapFilledCarrier x d n)
  | Sum.inl _ => U ⊓ originalOutgoingPuncturedOpen x d n
  | Sum.inr p => U ⊓ capFilledSmoothTubeImage x d n hn p

theorem originalOutgoingActualCover_sub (U : TopologicalSpace.Opens (CapFilledCarrier x d n))
    (i : Unit ⊕ CapSurface x) : (originalOutgoingActualCover x d n hn U i : Set (CapFilledCarrier x d n)) ⊆ (U : Set (CapFilledCarrier x d n)) := by
  cases i <;> exact fun _ h => h.1

theorem originalOutgoingActualCover_covers (U : TopologicalSpace.Opens (CapFilledCarrier x d n))
    (q : CapFilledCarrier x d n) (hq : q ∈ U) :
    ∃ i, q ∈ originalOutgoingActualCover x d n hn U i := by
  by_cases h : q ∈ range (capBranchInclusion x d n)
  · obtain ⟨p,rfl⟩ := h
    exact ⟨Sum.inr p,hq,capBranchPoint_mem_fullChart x d n p⟩
  · refine ⟨Sum.inl (),hq,?_⟩
    change q ∈ range (capCoverInclusion x d n)
    rwa [originalOutgoingPuncture_range_readback]

#print axioms originalOutgoingActualCover_covers
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
