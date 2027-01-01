import Outgoing1099ActualEmbeddingV3
import Outgoing1099FullPreimageV2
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

open Geometry.GG02.Outgoing809

open Geometry.GG02.OriginalWeight809 Geometry.GG02.Reentry983


open Geometry.GG02.Repair809 SourceCornerChartMeasure

open GG08Reentry1030 GG08Reentry1031

theorem outgoing1099_native_full_measure
 (sigma:Measure (CapFilledCarrier x d n)) (q:actual962FullPiece x d n):
 actualOutgoingMeasureOnX x d S.completion
  ((n:ℝ≥0∞)⁻¹ • Measure.map (capBranchedProjection x d n) sigma)=
 (n:ℝ≥0∞)⁻¹ • Measure.map
  (fun z=>Geometry.GP942.Rescue809.outgoingInclusion x d S.completion (actual962PiecePoint x d n q z))
  (sigma.restrict (actual962FullPiece x d n)) :=by
 let inc:=Geometry.GP942.Rescue809.outgoingInclusion x d S.completion
 let F:=fun z=>inc (actual962PiecePoint x d n q z)
 have hi:Measurable inc:=(Geometry.GP942.Rescue809.outgoingInclusion_open x d S.completion).continuous.measurable
 have hf:AEMeasurable F (sigma.restrict (actual962FullPiece x d n)):=
  ((Geometry.GP942.Rescue809.outgoingInclusion_open x d S.completion).continuous.comp_continuousOn
   (actual962_piece_point_continuous x d n q)).aemeasurable (outgoing1099_full_open x d n).measurableSet
 apply Measure.ext
 intro A hA
 rw [actualOutgoingMeasureOnX_apply]
 change ((n:ℝ≥0∞)⁻¹ • Measure.map (capBranchedProjection x d n) sigma)
   (outgoingAttachmentClosedPoint x d '' inc ⁻¹' A)=
  ((n:ℝ≥0∞)⁻¹ • Measure.map F (sigma.restrict (actual962FullPiece x d n))) A
 have hm:MeasurableSet (outgoingAttachmentClosedPoint x d '' inc ⁻¹' A):=
  (outgoing1099_closed_embedding x d).measurableSet_image.mpr (hi hA)
 rw [Measure.smul_apply,Measure.smul_apply,
  Measure.map_apply (capBranchedProjection_continuous x d n).measurable hm,
  outgoing1099_full_preimage x d n S q A,
  Measure.map_apply_of_aemeasurable hf hA,
  Measure.restrict_apply' (outgoing1099_full_open x d n).measurableSet,Set.inter_comm]
#print axioms outgoing1099_native_full_measure
end KnotHolonomy.ContractRevision20261117.SourceForward0306
