import Outgoing1039LocalSlotsV2
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology MeasureTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.G5R812
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts SourceActualSeifertCap SourceCapBranchedCarrier SourceActualCollarIdentification
open KnotHolonomy.ContractRevision20261110
open SourceActualCapAttachment SourceActualIncomingUnknotCollar001 SourceActualIncomingAttachment001 SourceActualTwoCapGluing001
open SourceActualTwoCapComplement SourceActualTwoCapShrunkCover
open GG01
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Completion.Geometry d.disk) (n : ℕ)
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDGeometry
open KnotHolonomy.ContractRevision20261110.SourceActualTwoCapDivisor001
open KnotHolonomy.ContractRevision20261109.SourceOpenCollarGluing
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP01
open KnotHolonomy.Geometry KnotHolonomy.ContractRevision20261020.PositiveWeightSupply Completion
open Manifold
open scoped ContDiff Manifold
open KnotHolonomy.ContractRevision20261020 NativeEndParameterGeometry
open KnotHolonomy.Dots.Development.SingularAnalysis NormalCone
open GG13 GG17
open MeasureTheory
universe u
variable (S : ASDSetup.Raw.{u} d.disk n x.omega)
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.Dots.Development ReferenceConnection SingularAnalysis.NormalCone
open GG13CoverNative GG17 GG20 GG24 GG25Canonical
open KnotHolonomy.ContractRevision20261109.SourceNativeProductAngleCover
open KnotHolonomy.ContractRevision20261020 NativeOriginalConeCoverMetric NativeNormalCoverMetricRegularity
open ASDNormalConventions SourceCapBranchedCarrier SourceActualSeifertCap

open KnotHolonomy.ContractRevision20261110.SourceActualTwoCapMetricPieces001
open GG06 GG25Canonical
open SourceCapFullDiskTransition SourceCapFilledChartedSpace SourceCapFilledSmoothManifold
open KnotHolonomy.ContractRevision20261111.SourceActualTwoCapMetricMeasure013
open KnotHolonomy.ContractRevision20261110.SourceActualCapOrdinaryMetric001
open scoped BigOperators
open SourceActualTwoCapMeasurePartition SourceActualIncomingMetricWindows001
open SourceActualIncomingPhysicalMeasure001 SourceActualIncomingMetricDescent001
open SourceActualTwoCapMetricPieces001 SourceActualCapOrdinaryMetric001
open SourceActualTwoCapMetricRefinement002
open KnotHolonomy.ContractRevision20261111
open SourceActualTwoCapMeasureTransport001 SourceActualOutgoingMeasureSeam004
open SourceActualIncomingMeasureSeam005 SourceActualTwoCapDirectFiniteMeasure001
open SourceActualTwoCapActualPhysicalMeasure006 SourceActualTwoCapPieceDiffeomorph001

open KnotHolonomy.Geometry.SeifertRadialPushIn (ClosedBall4)
local instance : MeasurableSpace (CapFilledCarrier x d n) := borel _
local instance : BorelSpace (CapFilledCarrier x d n) := ⟨rfl⟩
open SourceUnknotNormalCoordinates SourceCapBranchedTopology SourceNativeDiskPositiveLift
open SourceNativeDiskWinding SourceNativeDiskRadial SourceNativeProductAngleCover
set_option allowUnsafeReducibility true in
attribute [local reducible] axisBox fullDisk
open SourceCapFilledDeckSmooth SourceCapFilledDeckPeriod
open SourceActualCapInteriorModel SourceActualCapInteriorMembership

open SourceOpenInclusionSmooth001

open SourceCapFilledCompact SourceCapFilledHausdorff

local instance (G:Completion.Geometry d.disk) : TopologicalSpace (ActualTwoCapAttachment x d G) := originalNativeFilledAttachmentTopology x d G


open SourceActualIncomingMetricRestriction001 SourceActualIncomingGlobalMetric001
open SourceActualIncomingNativeCapDescent001 SourceActualIncomingNativeCapGauge001
namespace GG08Reentry1041
open SourceActualCapProjectionMetric001
open GG08Reentry1033 Filter SourceCapPuncturedProjection SourceActualCapEvenlyCovered

open Geometry.GG02.Outgoing809 Geometry.GG02.OriginalWeight809 Geometry.GG02.Reentry983
open Geometry.GG02.Reentry1002 Geometry.GG02.OutgoingFields809

theorem outgoing1041_actual_regular_piece (hn : 0 < n) (q : actual962FullPiece x d n) (z : E4)
 (hz : z ∈ (outgoing809NormalizedChart x d n S hn q).domain)
 (reg : (outgoing809NormalizedChart x d n S hn q).projection z ∉ actualTwoCapDivisor x d S.completion) :
 let a := actual950OutgoingWeight x d n hn q (outgoing809SignData x d n S hn q).center
 let r := (retained950NativeGauge a).symm
 let c := actual962Chart x d n hn q (r z)
 c ∈ range (capCoverInclusion x d n) ∧
 ∃ b : outgoingComplementOpen x d,
 (outgoingComplementInclusion x d S.completion b).val = (outgoing809NormalizedChart x d n S hn q).projection z ∧
 actualOutgoingClosedBallPoint x d b = capBranchedProjection x d n c := by
 intro a r c
 have full : c ∈ actual962FullPiece x d n := (actual950_family_domain x d n S hn q (r z) hz.1).2
 have pj : (outgoing809NormalizedChart x d n S hn q).projection z = actual962SameX x d n S hn q (r z) := by
  change (actual966ChartAt x d n S hn q).projection (r z) = _
  rw [actual950_family_projection]
 have non : actual962SameX x d n S hn q (r z) ∉ actualTwoCapDivisor x d S.completion := pj ▸ reg
 let b0 := actual962PiecePoint x d n q c
 have rr : b0.val ∉ sourceCapDivisor x d :=
  (not_congr (actualTwoCapDivisor_outgoing_readback x d S.completion b0)).mp non
 let b : outgoingComplementOpen x d := ⟨b0,rr⟩
 refine ⟨(actual966_nondivisor_iff x d n S hn q (r z) full).mp non,b,pj.symm,?_⟩
 apply Subtype.ext
 exact actual962_piece_point_val x d n q full
#print axioms outgoing1041_actual_regular_piece
end GG08Reentry1041
end KnotHolonomy.ContractRevision20261117.SourceForward0306
