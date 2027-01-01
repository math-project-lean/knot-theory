import Full809PieceFamily
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Registry809
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Incoming809
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.Outgoing809
noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.FullFamily809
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


theorem actual949_family_covers (hn:0<n)
 (y:ActualTwoCapAttachment x d S.completion) :
 ∃i:Actual949ChartIndex x d n S,∃v∈(actual949ChartFamily x d n S hn i).domain,
 (actual949ChartFamily x d n S hn i).projection v=y := by
 obtain ⟨q,rfl⟩:=collarQuotient_surjective (actualTwoCapOverlap x d S.completion) y
 rcases q with (q|q)|q
 · obtain ⟨r,v,hv,he⟩:=actual966_outgoing_covering_family x d n S hn q
   exact ⟨.inl r,v,hv,he⟩
 · have hm:Geometry.GP942.Rescue809.incomingInclusion x d S.completion q∈
    (incoming949Chart x d n S hn q).projection '' (incoming949Chart x d n S hn q).domain := by
    rw [incoming949_chart_whole_piece x d n S hn q]
    exact ⟨q,rfl⟩
   obtain ⟨v,hv,he⟩:=hm
   exact ⟨.inr (.inl q),v,hv,he⟩
 · exact actual949_retained_hit x d n S hn q

theorem actual949_finite_original_cover (hn:0<n) :
 ∃t:Finset (Actual949ChartIndex x d n S),
 ∀y:ActualTwoCapAttachment x d S.completion,
 ∃i∈t,∃v∈(actual949ChartFamily x d n S hn i).domain,
 (actual949ChartFamily x d n S hn i).projection v=y := by
 classical
 let C:=actual949ChartFamily x d n S hn
 obtain ⟨t,ht⟩:=Geometry.GP942.Rescue809.compact809_finite_cover x d S.completion
   (fun i=>(C i).projection '' (C i).domain)
   (fun i=>(C i).projection_open _ (C i).domain_open Subset.rfl)
   (by intro y;obtain ⟨i,v,hv,he⟩:=actual949_family_covers x d n S hn y;exact ⟨i,v,hv,he⟩)
 exact ⟨t,ht⟩

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.FullFamily809
