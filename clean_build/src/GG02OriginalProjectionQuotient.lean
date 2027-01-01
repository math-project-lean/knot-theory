import GG02OriginalProjectionFibers
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts SourceActualSeifertCap SourceActualCapCyclicCover
open SourceActualCapCyclicFibers SourceActualCapPositiveDeck SourceActualCapSlitDeck
open SourceCapBranchedTopology SourceCapFilledCompact SourceCapProjectionMatchingNeighborhood
open SourceCapBranchedCarrier SourceCapFullDiskTransition SourceCapFilledDeckSmooth SourceCapFilledDeckPeriod
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
theorem originalCapProjection_isQuotientMap (hn : 0<n) :
    IsQuotientMap (capBranchedProjection x d n) := by
  letI : CompactSpace (CapFilledCarrier x d n) := capFilled_compactSpace x d n hn
  exact (capBranchedProjection_continuous x d n).isClosedMap.isQuotientMap
    (capBranchedProjection_continuous x d n) (capBranchedProjection_surjective x d n)
#print axioms originalCapProjection_isQuotientMap
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
