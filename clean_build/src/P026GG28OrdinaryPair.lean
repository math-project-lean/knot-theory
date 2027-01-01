import P026GG28RetainedLocalFibre
import P026OrdinaryActualFrame
import P026FibreExtension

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


open Geometry.GG02 SourceActualCapEvenlyCovered
open scoped ENNReal
open SourceActualIncomingBallNative001
local instance : MeasurableSpace incomingCapBall := borel _
local instance : BorelSpace incomingCapBall := ⟨rfl⟩


open GG09Selected1061
local instance : MeasurableSpace (ActualTwoCapAttachment x d S.completion) := borel _
local instance : BorelSpace (ActualTwoCapAttachment x d S.completion) := ⟨rfl⟩

open Geometry.GG02.Outgoing809 Geometry.GG02.OriginalWeight809

open SourceCornerChartMeasure

open GG08Reentry1031

open Geometry.GG06.Rescue809 Geometry.GG02.OriginalFrame809
open Geometry.GG02.Reentry983 Geometry.GG02.Reentry984 Geometry.GG02.Reentry987
open Geometry.GG02.OriginalBeta809 GG08Reentry1029

open Geometry.GG02.Reentry996 Geometry.GG13 Geometry.GG17
open KnotHolonomy.ContractRevision20261109 SourceFiniteFourier SourceActualCapNativeCoverTransition
open KnotHolonomy.Dots.Development.SingularAnalysis.CompatibleCover
open KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone
open KnotHolonomy.Dots.Development.ReferenceConnection (normalComplexCLM)





set_option maxRecDepth 4096


namespace P026GG28OrdinaryPair
open P026Ordinary
open Geometry.GG02.Reentry1012 Geometry.GG02.Reentry1013

theorem ordinaryPoint_eq (β : ℝ)
    (q r : capAttachmentOriginalPiece x d S.completion)
    (a : (retained949RegularChart x d n S q).domain)
    (b : (retained949RegularChart x d n S r).domain) (z w : E4)
    (hz : z ∈ (retained809OrdinaryNormalizedChart x d n S β q a).domain)
    (hw : w ∈ (retained809OrdinaryNormalizedChart x d n S β r b).domain)
    (same : (retained809OrdinaryNormalizedChart x d n S β q a).projection z =
      (retained809OrdinaryNormalizedChart x d n S β r b).projection w) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.completion.ambientT2
    ordinaryPoint x d S q a z = ordinaryPoint x d S r b w := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.completion.ambientT2
  apply Subtype.ext
  rw [ordinaryPoint_val x d S β q a z hz, ordinaryPoint_val x d S β r b w hw]
  exact (ordinary1012_normalized_parameter_same x d n S β q r a b z w hz hw same).2.2

theorem retainedPoint_offAxis (hn : 0 < n) (β : ℝ)
    (p : Completion.Surface d.disk) (a : retained949Domain x d n S p)
    (q : capAttachmentOriginalPiece x d S.completion)
    (b : (retained949RegularChart x d n S q).domain) (z w : E4)
    (hz : z ∈ (retained809NormalizedChart x d n S hn β p a).domain)
    (hw : w ∈ (retained809OrdinaryNormalizedChart x d n S β q b).domain)
    (same : (retained809NormalizedChart x d n S hn β p a).projection z =
      (retained809OrdinaryNormalizedChart x d n S β q b).projection w) :
    (retained950NativeGauge (retained984Weight x d n S p a.val)).symm z ∈
      OffAxisSource n (S.atlas.charts p).chart := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.completion.ambientT2
  obtain ⟨hs, _, heq⟩ := mixed1013_normalized_parameter_same x d n S hn β p a q b z w hz hw same
  refine ⟨hs, ?_⟩
  rw [heq, ← ordinaryPoint_val x d S β q b w hw]
  exact (ordinaryPoint x d S q b w).property

def retainedOrdinarySource (hn : 0 < n) (β : ℝ)
    (p : Completion.Surface d.disk) (a : retained949Domain x d n S p)
    (q : capAttachmentOriginalPiece x d S.completion)
    (b : (retained949RegularChart x d n S q).domain) (z w : E4)
    (hz : z ∈ (retained809NormalizedChart x d n S hn β p a).domain)
    (hw : w ∈ (retained809OrdinaryNormalizedChart x d n S β q b).domain)
    (same : (retained809NormalizedChart x d n S hn β p a).projection z =
      (retained809OrdinaryNormalizedChart x d n S β q b).projection w) :
    OffAxisSource n (S.atlas.charts p).chart :=
  ⟨_, retainedPoint_offAxis x d n S hn β p a q b z w hz hw same⟩

theorem retainedOrdinaryPoint_eq (hn : 0 < n) (β : ℝ)
    (p : Completion.Surface d.disk) (a : retained949Domain x d n S p)
    (q : capAttachmentOriginalPiece x d S.completion)
    (b : (retained949RegularChart x d n S q).domain) (z w : E4)
    (hz : z ∈ (retained809NormalizedChart x d n S hn β p a).domain)
    (hw : w ∈ (retained809OrdinaryNormalizedChart x d n S β q b).domain)
    (same : (retained809NormalizedChart x d n S hn β p a).projection z =
      (retained809OrdinaryNormalizedChart x d n S β q b).projection w) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.completion.ambientT2
    coverPoint n (S.atlas.charts p).chart
      (retainedOrdinarySource x d n S hn β p a q b z w hz hw same) =
      ordinaryPoint x d S q b w := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.completion.ambientT2
  apply Subtype.ext
  change uniformizingMap S.completion n (S.atlas.charts p).chart
    ((retained950NativeGauge (retained984Weight x d n S p a.val)).symm z) = _
  rw [ordinaryPoint_val x d S β q b w hw]
  exact (mixed1013_normalized_parameter_same x d n S hn β p a q b z w hz hw same).2.2

end P026GG28OrdinaryPair
end KnotHolonomy.ContractRevision20261117.SourceForward0306
