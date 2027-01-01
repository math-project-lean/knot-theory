import Field809AllAxes
import Field809GaugeNormal
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Registry809
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Incoming809
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.Outgoing809
noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.FieldTransport809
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
open GG06.Rescue809 GG25Canonical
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



open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306
open SourceActualIncomingBallNative001



open GG02.OriginalBeta809 GG02.OriginalFrame809 GG02.OriginalWeight809

open GG02.NormalizedFamily809 GG02.FullFamily809 GG02.Reentry983 GG02.Reentry984

def normalized809Origin :Normalized809Index x d n S→Actual949ChartIndex x d n S
 | .inl q=>.inl q
 | .inr (.inl q)=>.inr (.inl q)
 | .inr (.inr (.inl q))=>.inr (.inr (.inl q))
 | .inr (.inr (.inr q))=>.inr (.inr (.inr q.1))

def normalized809Coordinate (hn:0<n) :Normalized809Index x d n S→(E4≃L[ℝ]E4)
 | .inl q=>(retained950NativeGauge (actual950OutgoingWeight x d n hn q (outgoing809SignData x d n S hn q).center)).symm
 | .inr (.inl _)=>ContinuousLinearEquiv.refl ℝ _
 | .inr (.inr (.inl q))=>(retained950NativeGauge (retained984Weight x d n S q.1 q.2.val)).symm
 | .inr (.inr (.inr q))=>(retained950NativeGauge (retained809OrdinaryWeight x d n S q.1 q.2.val)).symm

theorem normalized809_coordinate_readback (hn:0<n) (β:ℝ) (i:Normalized809Index x d n S)
 (z:E4) (hz:z∈(normalized809Family x d n S hn β i).domain):
 normalized809Coordinate x d n S hn i z∈(actual949ChartFamily x d n S hn (normalized809Origin x d n S i)).domain ∧
 (normalized809Family x d n S hn β i).projection z=
 (actual949ChartFamily x d n S hn (normalized809Origin x d n S i)).projection (normalized809Coordinate x d n S hn i z):=by
 rcases i with q|q|q|q
 · exact ⟨hz.1,rfl⟩
 · exact ⟨hz,rfl⟩
 · exact ⟨hz.1,rfl⟩
 · exact ⟨hz.1,rfl⟩

theorem normalized809_coordinate_normal (hn:0<n) (i:Normalized809Index x d n S) (z:E4):
 (normalized809Coordinate x d n S hn i z) 2=z 2 ∧ (normalized809Coordinate x d n S hn i z) 3=z 3:=by
 rcases i with q|q|q|q
 · exact field809_gauge_symm_normal _ z
 · exact ⟨rfl,rfl⟩
 · exact field809_gauge_symm_normal _ z
 · exact field809_gauge_symm_normal _ z

theorem normalized809_axis_exact (hn:0<n) (β:ℝ) (i:Normalized809Index x d n S)
 (z:E4) (hz:z∈(normalized809Family x d n S hn β i).domain):
 (normalized809Family x d n S hn β i).projection z∈actualTwoCapDivisor x d S.completion ↔
 z∈actual949NativeAxis x d n S (normalized809Origin x d n S i):=by
 obtain ⟨hm,he⟩:=normalized809_coordinate_readback x d n S hn β i z hz
 rw [he,actual949_axis_exact x d n S hn (normalized809Origin x d n S i) _ hm]
 obtain ⟨h2,h3⟩:=normalized809_coordinate_normal x d n S hn i z
 have hnrm:((normalized809Coordinate x d n S hn i z) 2=0 ∧ (normalized809Coordinate x d n S hn i z) 3=0) ↔ (z 2=0 ∧ z 3=0):=by rw [h2,h3]
 rcases i with q|q|q|q
 · rcases q with ⟨q|q,hq⟩
   · rfl
   · exact hnrm
 · exact hnrm
 · exact hnrm
 · rfl
#print axioms normalized809_coordinate_readback
#print axioms normalized809_axis_exact
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.FieldTransport809
