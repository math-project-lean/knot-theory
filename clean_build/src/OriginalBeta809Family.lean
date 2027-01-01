import OriginalBeta809Restriction
import Full809Orders
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Registry809
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Incoming809
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.Outgoing809
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.FullFamily809
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.OriginalBeta809
noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.OriginalBeta809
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



def actual949BetaFamily (hn:0<n) (β:ℝ) (i:Actual949ChartIndex x d n S) :
 Native949ChartData (ActualTwoCapAttachment x d S.completion) :=
 match i with
 | .inl _ => actual949ChartFamily x d n S hn i
 | .inr (.inl _) => actual949ChartFamily x d n S hn i
 | .inr (.inr _) => (actual949ChartFamily x d n S hn i).overOriginalOpen
     (actual950RetainedBetaImage x d S.completion β) (actual950RetainedBetaImage x d S.completion β).isOpen

theorem actual949_beta_family_covers (hn:0<n) (β:ℝ) (hβ:0<β)
 (y:ActualTwoCapAttachment x d S.completion) :
 ∃i:Actual949ChartIndex x d n S,∃v∈(actual949BetaFamily x d n S hn β i).domain,
 (actual949BetaFamily x d n S hn β i).projection v=y := by
 rcases actual950_beta_image_cover x d S.completion β hβ y with hV|ho|hi
 · obtain ⟨i,v,hv,he⟩:=actual949_family_covers x d n S hn y
   refine ⟨i,v,?_,?_⟩
   · rcases i with q|q|q
     · exact hv
     · exact hv
     · refine ⟨hv,?_⟩
       change (actual949ChartFamily x d n S hn (.inr (.inr q))).projection v∈actual950RetainedBetaImage x d S.completion β
       rw [he]
       exact hV
   · rcases i with q|q|q <;> exact he
 · obtain ⟨q,rfl⟩:=ho
   obtain ⟨r,v,hv,he⟩:=actual966_outgoing_covering_family x d n S hn q
   exact ⟨.inl r,v,hv,he⟩
 · obtain ⟨q,rfl⟩:=hi
   have hm:Geometry.GP942.Rescue809.incomingInclusion x d S.completion q∈
    (incoming949Chart x d n S hn q).projection '' (incoming949Chart x d n S hn q).domain := by
    rw [incoming949_chart_whole_piece x d n S hn q]
    exact ⟨q,rfl⟩
   obtain ⟨v,hv,he⟩:=hm
   exact ⟨.inr (.inl q),v,hv,he⟩

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.OriginalBeta809
