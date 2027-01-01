import Partition1065Physical
import Partition1065Measurable
import Retained1065MetricLawV2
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


local instance : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
local instance : BorelSpace (ASDGeometry.Complement S.completion) := ⟨rfl⟩
local instance : MeasurableSpace (ActualTwoCapAttachment x d S.completion) := borel _
local instance : BorelSpace (ActualTwoCapAttachment x d S.completion) := ⟨rfl⟩

/-- Original physical piece measures and the same literal R013 total measure. -/
structure GG10Data (hn:0<n)
 (g:∀_z:CapFilledCarrier x d n,E4→L[ℝ]E4→L[ℝ]ℝ)
 (sigma:Measure (CapFilledCarrier x d n)) (nu:Measure ClosedBall4)
 (beta:ℝ) (mu:Measure (ActualTwoCapAttachment x d S.completion))
 (D:GG07Data x d n S hn) (M:GG08Data x d n S hn g D) : Prop where
 localData : GG09Data x d n S hn g sigma nu D M
 retainedGramVolume :
  let :=S.completion.ambientCharts
  let :=S.completion.ambientManifold
  ∀a:ASDGeometry.Complement S.completion,
   Measure.map (extChartAt (𝓡 4) a) (S.measure.restrict (extChartAt (𝓡 4) a).source)=
    ((volume:Measure E4).withDensity (fun z=>ENNReal.ofReal (Real.sqrt
     (ASDGeometry.chartMetricGram S.completion S.metricData.metric a z).det))).restrict
      (extChartAt (𝓡 4) a).target
 retainedNativeGram : Retained1065NativeGramLaw x d n S
 incomingNull : actualIncomingMeasureOnX x d S.completion (incomingActualPhysicalMeasure x d S hn)
  (actualTwoCapDivisor x d S.completion)=0
 outgoingNull : actualOutgoingMeasureOnX x d S.completion nu (actualTwoCapDivisor x d S.completion)=0
 retainedNull : actualRetainedOriginalMeasureOnX x d S beta (actualTwoCapDivisor x d S.completion)=0
 directPartition : mu=actualDirectPhysicalMeasure x d S beta nu (incomingActualPhysicalMeasure x d S hn)
 outgoingOpen : IsOpen (actualMeasureOutgoing x d S.completion)
 incomingOpen : IsOpen (actualMeasureIncoming x d S.completion)
 remainderMeasurable : MeasurableSet ((actualMeasureOutgoing x d S.completion ∪ actualMeasureIncoming x d S.completion)ᶜ)
 capsDisjoint : Disjoint (actualMeasureOutgoing x d S.completion) (actualMeasureIncoming x d S.completion)
 pieceCover : actualMeasureOutgoing x d S.completion ∪ actualMeasureIncoming x d S.completion ∪
  range (retainedOriginalInclusion x d S.completion beta)=univ
 retainedSeam : ∀a:capAttachmentOriginalPiece x d S.completion,
  rightInclusion (actualTwoCapOverlap x d S.completion) a∈actualTwoCapDivisor x d S.completion ↔
   a∈twoCapOriginalDivisor x d S.completion
 incomingSeam : ∀a:incomingCapBall,
  leftInclusion (actualTwoCapOverlap x d S.completion) (Sum.inr a)∈actualTwoCapDivisor x d S.completion ↔
   a∈incomingCapDivisor
 totalNull : mu (actualTwoCapDivisor x d S.completion)=0

theorem GG10Data.ofSameWitness (hS:S.GeometryConditions) (hn:0<n)
 (g:∀_z:CapFilledCarrier x d n,E4→L[ℝ]E4→L[ℝ]ℝ)
 (sigma:Measure (CapFilledCarrier x d n)) (nu:Measure ClosedBall4)
 (beta:ℝ) (hb:0<beta) (mu:Measure (ActualTwoCapAttachment x d S.completion))
 (D:GG07Data x d n S hn) (M:GG08Data x d n S hn g D)
 (N:GG09Data x d n S hn g sigma nu D M)
 (meas:mu=actualDirectPhysicalMeasure x d S beta nu (incomingActualPhysicalMeasure x d S hn)) :
 GG10Data x d n S hn g sigma nu beta mu D M :=by
 obtain ⟨hi,ho⟩:=gg10_1064_actual_cap_images x d n S hn g sigma nu D M N
 obtain ⟨op,ip,rm,dis,cover⟩:=partition1065_actual_measurable x d n S beta hb
 refine {
  localData:=N
  retainedGramVolume:=retained1065_original_Gram_volume x d n S hS
  retainedNativeGram:=retained1065_original_native_metric_law x d n S hS
  incomingNull:=hi,outgoingNull:=ho
  retainedNull:=retained1065_physical_divisor_null x d n S beta
  directPartition:=meas,outgoingOpen:=op,incomingOpen:=ip,remainderMeasurable:=rm
  capsDisjoint:=dis,pieceCover:=cover
  retainedSeam:=actualTwoCapDivisor_right x d S.completion
  incomingSeam:=actualTwoCapDivisor_incoming_readback x d S.completion
  totalNull:=?_ }
 rw [meas]
 exact partition1065_same_physical_null x d n S hn g sigma nu D M N beta
#print axioms GG10Data.ofSameWitness
end KnotHolonomy.ContractRevision20261117.SourceForward0306
