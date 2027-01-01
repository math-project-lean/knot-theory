import KnotHolonomy.ContractRevision20261109.SourceCapCoverChartReadback
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG06OutgoingShrunkRegularDensity
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology Manifold
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG06
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 KnotHolonomy.ContractRevision20261110
open SourceEndpointContracts SourceActualSeifertCap SourceCapBranchedCarrier SourceCapBranchedTopology SourceCapFilledChartedSpace
open SourceCapFullDiskTransition SourceActualCapAttachment SourceActualTwoCapGluing001
open KnotHolonomy.ContractRevision20261114 SourceCapInteriorPositiveDeckHomeomorphism074 SourceCapFilledPositiveDeckHomeomorphism074
open KnotHolonomy.Geometry.SeifertRadialPushIn (ClosedBall4)
open GG06 GP02 SourceOpenCollarGluing
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
local notation "F" => capFilledPositiveDeck x d n
local notation "Y" => CapFilledCarrier x d n
local notation "I4" => 𝓡∂ 4
open GG07 ActualCapFilledPositiveDeckPeriod074
open SourceCapHalfspaceModel SourceCapFullModelDiffeomorph SourceCapFilledChartEmbedding SourceCapSmoothChartReadback
open SourceActualCapNormalCharts SourceActualCapContractibleCharts SourceActualCapLocalBaseRetraction SourceActualCapLocalNativeTube SourceCapLocalNativeLift SourceActualCapInteriorModel
open SC02
local notation "Ih" => modelWithCornersEuclideanHalfSpace 4
open SourceCapCoverChartReadback SourceActualCapCyclicCover
theorem outgoingRegularChart_physicalBase (r z : outgoingFullPiece x d n)
    (a : CapCyclicComplementCover x d n) (center : r.val=Sum.inl a) (hz : z∈(outgoingE4Chart x d n hn r).source) :
    outgoingE4Chart x d n hn r z = Ih (capCoverBaseChart x d n a (capBranchedProjection x d n z.val)) := by
  let p := fullPieceInTrueInterior x d n hn r
  let v := fullPieceInTrueInterior x d n hn z
  have hs : v∈(sc02Chart x d n hn p).source := hz.2
  have old := sc02Chart_mem_original_source x d n hn p v hs
  change z.val∈(capFilledChartAt x d n hn r.val).source at old
  rw [center] at old
  change sc02Chart x d n hn p v=_
  rw [sc02Chart_val]
  change Ih (capFilledChartAt x d n hn r.val z.val)=_
  rw [center]; exact congrArg Ih (capFilledCoverChart_projection_value x d n a z.val old)
#print axioms outgoingRegularChart_physicalBase
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG06
