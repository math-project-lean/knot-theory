import Outgoing1098SelectedFieldsV3
import AE1098MapCompositionV2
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

theorem outgoing1098_selected_Q (hn:0<n) (k:Circle)
 (g:∀_z:CapFilledCarrier x d n,E4→L[ℝ]E4→L[ℝ]ℝ)
 (sigma:Measure (CapFilledCarrier x d n)) (nu:Measure ClosedBall4)
 (W:TopologicalSpace.Opens (CapFilledCarrier x d n)) (V:TopologicalSpace.Opens ClosedBall4)
 (phys:ActualOutgoingPhysicalTuple x d n S hn k g sigma nu W V)
 (D:GG07Data x d n S hn) (M:GG08Data x d n S hn g D)
 (i:Fin D.charts.finite.size) (a:_)
 (hm:(Sum.inr a:CapFilledCarrier x d n)∈actual962FullPiece x d n)
 (hi:D.charts.finite.index i=Sum.inl ⟨Sum.inr a,hm⟩):
 let q:actual962FullPiece x d n:=⟨Sum.inr a,hm⟩
 actualNormalizedChartGram x d n S hn g D M i=
 (n:ℝ≥0∞)⁻¹ • Measure.map
  (fun z=>Geometry.GP942.Rescue809.outgoingInclusion x d S.completion (actual962PiecePoint x d n q z))
  (sigma.restrict (outgoing1093Region x d n S hn q)) :=by
 intro q
 obtain ⟨ci,ord,te,proj⟩:=outgoing1098_selected_fields x d n S hn g D M i a hm hi
 let c:=actual950OutgoingWeight x d n hn q (outgoing809SignData x d n S hn q).center
 let r:=(retained950NativeGauge c).symm
 let j:=actual962Chart x d n hn q
 let H:=outgoing1093Physical x d n S hn q
 let F:=fun z=>Geometry.GP942.Rescue809.outgoingInclusion x d S.completion (actual962PiecePoint x d n q z)
 let Z:=outgoing1093Region x d n S hn q
 let lam:Measure E4:=(volume.restrict (D.charts.chart i).domain).withDensity
  (gg09_1048GramDensity (M.metric.tensor i))
 have fixed:capFilledPositiveDeck x d n q.val=q.val:=by rfl
 have sig:sigma.restrict Z=Measure.map H lam:=by
  change sigma.restrict Z=Measure.map H ((volume.restrict (D.charts.chart i).domain).withDensity
   (gg09_1048GramDensity (M.metric.tensor i)))
  rw [ci,te]
  exact outgoing1097_normalized_sigma x d n S hn k g sigma nu W V phys a hm
 have sub:MapsTo r (D.charts.chart i).domain j.source:=by
  intro y hy
  rw [ci,outgoing1097_normalized_domain x d n S hn a hm] at hy
  exact hy.1
 have hh:AEMeasurable H lam:=
  (j.continuousOn.comp r.continuous.continuousOn sub).aemeasurable
   (D.charts.chart i).domain_open.measurableSet |>.mono_ac (withDensity_absolutelyContinuous _ _)
 have sf:Z⊆actual962FullPiece x d n:=fun _ hz=>
  ((actual962_window_data x d n hn q fixed).2.2.1 hz.1).2
 have hf:AEMeasurable F (Measure.map H lam):=by
  rw [←sig]
  exact ((Geometry.GP942.Rescue809.outgoingInclusion_open x d S.completion).continuous.comp_continuousOn
   ((actual962_piece_point_continuous x d n q).mono sf)).aemeasurable
    (outgoing1093_region_open x d n S hn q fixed).measurableSet
 have comp:=ae1098_map_comp hh hf
 change ((D.charts.chart i).order:ℝ≥0∞)⁻¹ • Measure.map (D.charts.chart i).projection lam=_
 rw [ord,proj]
 change (n:ℝ≥0∞)⁻¹ • Measure.map (F∘H) lam=_
 rw [←comp,←sig]
#print axioms outgoing1098_selected_Q
end KnotHolonomy.ContractRevision20261117.SourceForward0306
