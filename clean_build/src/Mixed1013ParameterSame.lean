import Retained1013MixedDensity
noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.Reentry1013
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
theorem mixed1013_normalized_parameter_same (hn:0<n) (β:ℝ)
 (p:Completion.Surface d.disk) (a:retained949Domain x d n S p)
 (q:capAttachmentOriginalPiece x d S.completion)
 (b:(retained949RegularChart x d n S q).domain) (z w:E4)
 (hz:z∈(retained809NormalizedChart x d n S hn β p a).domain)
 (hw:w∈(retained809OrdinaryNormalizedChart x d n S β q b).domain)
 (same:(retained809NormalizedChart x d n S hn β p a).projection z=
   (retained809OrdinaryNormalizedChart x d n S β q b).projection w):
 letI:=S.completion.ambientCharts
 letI:=S.completion.ambientManifold
 letI:=S.completion.ambientT2
 let za:=(retained950NativeGauge (retained984Weight x d n S p a.val)).symm z
 let wb:=(retained950NativeGauge (retained809OrdinaryWeight x d n S q b.val)).symm w
 za∈uniformizingSource S.completion n (S.atlas.charts p).chart ∧
 wb∈(retained949OrdinaryParameter x d n S q).source ∧
 uniformizingMap S.completion n (S.atlas.charts p).chart za=(retained949OrdinaryParameter x d n S q) wb :=by
 let :=S.completion.ambientCharts
 let :=S.completion.ambientManifold
 let :=S.completion.ambientT2
 intro za wb
 obtain ⟨ha,πa,_beta,_gauge⟩:=retained996_readback x d n S hn β p a z hz
 obtain ⟨hb,rb,pb,πb⟩:=retained949_ordinary_parameter_readback x d n S q wb hw.1
 have h:retained949Map x d n S p ⟨za,ha⟩=
   rightInclusion (actualTwoCapOverlap x d S.completion) rb:=πa.symm.trans (same.trans πb)
 change rightInclusion (actualTwoCapOverlap x d S.completion)
   (⟨uniformizingMap S.completion n (S.atlas.charts p).chart za,ha.2⟩:capAttachmentOriginalPiece x d S.completion)=_ at h
 have eq:=(rightInclusion_isOpenEmbedding (actualTwoCapOverlap x d S.completion)).injective h
 exact ⟨ha.1,hb,(congrArg Subtype.val eq).trans pb.symm⟩
#print axioms mixed1013_normalized_parameter_same
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.Reentry1013
