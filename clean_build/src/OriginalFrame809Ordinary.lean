import OriginalFrame809OrdinaryWeight
noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.OriginalFrame809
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




open KnotHolonomy.ContractRevision20261117.SourceForward0306.Registry809
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.Reentry983
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.OriginalBeta809

def retained809OrdinaryBase (q:capAttachmentOriginalPiece x d S.completion)
 (v:(retained949RegularChart x d n S q).domain):TopologicalSpace.Opens (ActualTwoCapAttachment x d S.completion):=
 Classical.choose (retained809_ordinary_positive_base x d n S q v.val v.property)

def retained809OrdinaryNormalizedChart (β:ℝ) (q:capAttachmentOriginalPiece x d S.completion)
 (v:(retained949RegularChart x d n S q).domain):Native949ChartData (ActualTwoCapAttachment x d S.completion):=
 let C:=retained949RegularChart x d n S q
 let V:=retained809OrdinaryBase x d n S q v
 (C.overOriginalOpen ((actual950RetainedBetaImage x d S.completion β:Set _) ∩ V)
   ((actual950RetainedBetaImage x d S.completion β).isOpen.inter V.isOpen)).reframe
  (retained950NativeGauge (retained809OrdinaryWeight x d n S q v.val)).symm

theorem retained809_ordinary_normalized_center (β:ℝ) (q:capAttachmentOriginalPiece x d S.completion)
 (v:(retained949RegularChart x d n S q).domain)
 (hb:(retained949RegularChart x d n S q).projection v.val∈actual950RetainedBetaImage x d S.completion β):
 let a:=retained809OrdinaryWeight x d n S q v.val
 let c:=retained950NativeGauge a v.val
 c∈(retained809OrdinaryNormalizedChart x d n S β q v).domain ∧
 (retained809OrdinaryNormalizedChart x d n S β q v).projection c=(retained949RegularChart x d n S q).projection v.val:=by
 intro a c
 have hs:=(Classical.choose_spec (retained809_ordinary_positive_base x d n S q v.val v.property)).1
 constructor
 · change (retained950NativeGauge a).symm (retained950NativeGauge a v.val)∈(retained949RegularChart x d n S q).domain ∧
    (retained949RegularChart x d n S q).projection ((retained950NativeGauge a).symm (retained950NativeGauge a v.val))∈
    (actual950RetainedBetaImage x d S.completion β:Set _) ∩ retained809OrdinaryBase x d n S q v
   rw [ContinuousLinearEquiv.symm_apply_apply]
   exact ⟨v.property,hb,hs⟩
 · change (retained949RegularChart x d n S q).projection ((retained950NativeGauge a).symm (retained950NativeGauge a v.val))=_
   rw [ContinuousLinearEquiv.symm_apply_apply]

theorem retained809_ordinary_normalized_positive (β:ℝ) (q:capAttachmentOriginalPiece x d S.completion)
 (v:(retained949RegularChart x d n S q).domain) (z:E4)
 (hz:z∈(retained809OrdinaryNormalizedChart x d n S β q v).domain):
 let a:=retained809OrdinaryWeight x d n S q v.val
 0<axis953Sign a*retained809OrdinaryWeight x d n S q ((retained950NativeGauge a).symm z):=by
 intro a
 exact (Classical.choose_spec (retained809_ordinary_positive_base x d n S q v.val v.property)).2 _ hz.1 hz.2.2
#print axioms retained809OrdinaryNormalizedChart
#print axioms retained809_ordinary_normalized_center
#print axioms retained809_ordinary_normalized_positive
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.OriginalFrame809
