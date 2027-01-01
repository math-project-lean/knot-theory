import Incoming1053MetricVolume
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
open scoped ENNReal
namespace GG09Incoming1053
open SourceCornerChartMeasure SourceChartMetricDensity SourceActualIncomingBallDensity001
open SourceActualIncomingPhysicalMeasure001 SourceActualIncomingBallNative001 Incoming809
local instance : MeasurableSpace incomingCapBall := borel _
local instance : BorelSpace incomingCapBall := ⟨rfl⟩
theorem actual_normalized_gram_measure (hn:0<n) (center:incomingCapBall) :
 incomingActualPhysicalMeasure x d S hn = (n:ℝ≥0∞)⁻¹ •
  Measure.map (incomingNativeBallMap n)
   (Measure.map (incoming863InverseChart center)
    (((volume:Measure E4).restrict (incomingCapBall:Set E4)).withDensity
     (gg09_1048GramDensity (GG08Reentry1028.incoming1028Tensor x d n S hn center)))) :=by
 rw [original_normalized_measure x d n S hn,actual_metric_volume x d n S hn center]

theorem actual_normalized_gram_axis_null (hn:0<n) (center:incomingCapBall) :
 ((n:ℝ≥0∞)⁻¹ • Measure.map (incomingNativeBallMap n)
   (Measure.map (incoming863InverseChart center)
    (((volume:Measure E4).restrict (incomingCapBall:Set E4)).withDensity
     (gg09_1048GramDensity (GG08Reentry1028.incoming1028Tensor x d n S hn center)))))
  incomingCapDivisor=0 :=by
 rw [←actual_normalized_gram_measure x d n S hn center]
 exact incomingActualPhysicalMeasure_divisor_zero x d S hn

theorem selected_actual_metric_volume (hn:0<n)
 (g:∀_z:CapFilledCarrier x d n,E4→L[ℝ]E4→L[ℝ]ℝ)
 (D:GG07Data x d n S hn) (M:GG08Data x d n S hn g D)
 (i:Fin D.charts.finite.size) (center:incomingCapBall)
 (hi:D.charts.finite.index i=Sum.inr (Sum.inl center)) :
 incomingActualMetricVolume x d S hn = Measure.map (incoming863InverseChart center)
  (((volume:Measure E4).restrict (D.charts.chart i).domain).withDensity
    (gg09_1048GramDensity (M.metric.tensor i))) :=by
 have te:M.metric.tensor i=GG08Reentry1028.incoming1028Tensor x d n S hn center :=by
  rw [M.actualTensor]
  simp only [GG08Reentry1034.selected1034Tensor,hi]
 have ci:D.charts.chart i=incoming949Chart x d n S hn center:=by
  simp only [GG06Data.chart,hi,Geometry.GG02.NormalizedFamily809.normalized809Family]
 rw [te,ci]
 have dom:(incoming949Chart x d n S hn center).domain=(incomingCapBall:Set E4):=
  (incoming949_chart_exact center).1
 rw [dom]
 exact actual_metric_volume x d n S hn center
#print axioms actual_normalized_gram_measure
#print axioms actual_normalized_gram_axis_null
#print axioms selected_actual_metric_volume
end GG09Incoming1053
end KnotHolonomy.ContractRevision20261117.SourceForward0306
