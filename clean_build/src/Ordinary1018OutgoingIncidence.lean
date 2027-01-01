import Cap1014NormalRatio
noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.Reentry1018
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG06.Rescue809
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.RetainedRepair809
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
open SourceActualCapCyclicCover



open SourceActualBallSmoothAtlas SourceActualBallSmoothInclusion SourceCapFilledChartEmbedding
open SourceCapHalfspaceModel SourceInteriorEuclideanCharts SourceCapFilledChartedSpace


open SourceSmoothCollarInclusions SourceActualTwoCapSmooth001




open GG02.OriginalFrame809 GG06.Reentry981 GG02.Reentry983
open GG02.Reentry996 GG02.Reentry984
open GG02.Reentry1014 GG02.Reentry1002 GG02.OriginalWeight809 GG02.Outgoing809
theorem ordinary1018_outgoing_incidence (hn:0<n) (β:ℝ)
 (r0:capAttachmentOriginalPiece x d S.completion)
 (a:(retained949RegularChart x d n S r0).domain)
 (q:actual962FullPiece x d n) (z w:E4)
 (hz:z∈(retained809OrdinaryNormalizedChart x d n S β r0 a).domain)
 (hw:w∈(outgoing809NormalizedChart x d n S hn q).domain)
 (same:(retained809OrdinaryNormalizedChart x d n S β r0 a).projection z=
   (outgoing809NormalizedChart x d n S hn q).projection w):
 letI:=S.completion.ambientCharts
 letI:=S.completion.ambientManifold
 letI:=S.completion.ambientT2
 let ga:=retained950NativeGauge (retained809OrdinaryWeight x d n S r0 a.val)
 let gb:=retained950NativeGauge (actual950OutgoingWeight x d n hn q (outgoing809SignData x d n S hn q).center)
 ∃c:capAttachmentBall x d,∃r:capAttachmentOriginalPiece x d S.completion,
 c.val=actual950OutgoingPhysicalProjection x d n hn q (gb.symm w) ∧
 r.val=retained949OrdinaryParameter x d n S r0 (ga.symm z) ∧
 Geometry.GP942.Rescue809.outgoingInclusion x d S.completion c=
   rightInclusion (actualTwoCapOverlap x d S.completion) r :=by
 let :=S.completion.ambientCharts
 let :=S.completion.ambientManifold
 let :=S.completion.ambientT2
 intro ga gb
 obtain ⟨_hs,r,rv,πr⟩:=retained949_ordinary_parameter_readback x d n S r0 (ga.symm z) hz.1
 let y:=actual962Chart x d n hn q (gb.symm w)
 have raw:gb.symm w∈(actual966ChartAt x d n S hn q).domain:=hw.1
 have full:y∈actual962FullPiece x d n:=(actual950_family_domain x d n S hn q _ raw).2
 let c:=actual962PiecePoint x d n q y
 have target:(outgoing809NormalizedChart x d n S hn q).projection w=
   Geometry.GP942.Rescue809.outgoingInclusion x d S.completion c:=by
  change (actual966ChartAt x d n S hn q).projection (gb.symm w)=_
  rw [actual950_family_projection]
  rfl
 have source:(retained809OrdinaryNormalizedChart x d n S β r0 a).projection z=
   rightInclusion (actualTwoCapOverlap x d S.completion) r:=πr
 exact ⟨c,r,actual962_piece_point_val x d n q full,rv.symm,target.symm.trans (same.symm.trans source)⟩
#print axioms ordinary1018_outgoing_incidence
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.Reentry1018
