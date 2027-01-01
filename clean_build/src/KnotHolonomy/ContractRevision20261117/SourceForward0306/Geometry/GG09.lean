import Original1062SameTuple
import Selected1061MonotoneExhaustion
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
open GG09Selected1061 GG09Incoming1053
open SourceActualCapEvenlyCovered SourceActualIncomingBallNative001
local instance : MeasurableSpace incomingCapBall := borel _
local instance : BorelSpace incomingCapBall := ⟨rfl⟩
local instance : MeasurableSpace (ActualTwoCapAttachment x d S.completion) := borel _
local instance : BorelSpace (ActualTwoCapAttachment x d S.completion) := ⟨rfl⟩

/-- Exact original full incoming normalization, not an independently selected measure. -/
def gg09IncomingGramQuotient (hn:0<n) (center:incomingCapBall) : Measure incomingCapBall :=
 (n:ℝ≥0∞)⁻¹ • Measure.map (incomingNativeBallMap n)
  (Measure.map (incoming863InverseChart center)
   (((volume:Measure E4).restrict (incomingCapBall:Set E4)).withDensity
    (gg09_1048GramDensity (GG08Reentry1028.incoming1028Tensor x d n S hn center))))

/-- Local full-native nullity and exact physical bindings on one prescribed finite atlas. -/
structure GG09Data (hn:0<n)
 (g:∀_z:CapFilledCarrier x d n,E4→L[ℝ]E4→L[ℝ]ℝ)
 (sigma:Measure (CapFilledCarrier x d n)) (nu:Measure ClosedBall4)
 (D:GG07Data x d n S hn) (M:GG08Data x d n S hn g D) : Prop where
 axisBorel : ∀i,MeasurableSet (D.charts.axis i)
 domainAxisBorel : ∀i,MeasurableSet ((D.charts.chart i).domain∩D.charts.axis i)
 euclideanAxisNull : ∀i,(volume:Measure E4) (D.charts.axis i)=0
 gramSmooth : ∀i,ContDiffOn ℝ ∞ (selectedRealGram x d n S hn g D M i) (D.charts.chart i).domain
 gramPositive : ∀i y,y∈(D.charts.chart i).domain→0<selectedRealGram x d n S hn g D M i y
 compactExhaustion : ∀i,∃(K:ℕ→Set E4)(B:ℕ→ℝ),Monotone K ∧ (∀m,IsCompact (K m)) ∧
  (∀m,K m⊆(D.charts.chart i).domain) ∧ (⋃m,K m)=(D.charts.chart i).domain ∧
  (∀m,0≤B m ∧ ∀y∈K m,0<selectedRealGram x d n S hn g D M i y ∧
   selectedRealGram x d n S hn g D M i y≤B m)
 gramAxisNull : ∀i,(((volume:Measure E4).restrict (D.charts.chart i).domain).withDensity
   (gg09_1048GramDensity (M.metric.tensor i))) (D.charts.axis i)=0
 normalizedAxisNull : ∀i,actualNormalizedChartGram x d n S hn g D M i
   (actualTwoCapDivisor x d S.completion)=0
 seamAxis : ∀(a:D.native.Arrow)y,y∈D.native.arrowDomain a→
  (y∈D.charts.axis (D.native.sourceChart a) ↔ D.native.arrow a y∈D.charts.axis (D.native.targetChart a))
 seamGramNull : ∀a:D.native.Arrow,
  (((volume:Measure E4).restrict (D.charts.chart (D.native.sourceChart a)).domain).withDensity
   (gg09_1048GramDensity (M.metric.tensor (D.native.sourceChart a))))
   (D.native.arrowDomain a∩D.native.arrow a ⁻¹' D.charts.axis (D.native.targetChart a))=0
 incomingSelected : ∀i center,D.charts.finite.index i=Sum.inr (Sum.inl center)→
  incomingActualMetricVolume x d S hn=Measure.map (incoming863InverseChart center)
   (((volume:Measure E4).restrict (D.charts.chart i).domain).withDensity
    (gg09_1048GramDensity (M.metric.tensor i)))
 incomingPhysical : ∀center,gg09IncomingGramQuotient x d n S hn center=incomingActualPhysicalMeasure x d S hn ∧
  gg09IncomingGramQuotient x d n S hn center incomingCapDivisor=0
 outgoingSigma : sigma (Set.range (capBranchInclusion x d n))=0
 outgoingNu : nu ((capPuncturedBallOpen x d:Set ClosedBall4)ᶜ)=0

theorem GG09Data.ofSameWitness (hn:0<n) (k:Circle)
 (g:∀_z:CapFilledCarrier x d n,E4→L[ℝ]E4→L[ℝ]ℝ)
 (sigma:Measure (CapFilledCarrier x d n)) (nu:Measure ClosedBall4)
 (W:TopologicalSpace.Opens (CapFilledCarrier x d n)) (V:TopologicalSpace.Opens ClosedBall4)
 (phys:ActualOutgoingPhysicalTuple x d n S hn k g sigma nu W V)
 (D:GG07Data x d n S hn) (M:GG08Data x d n S hn g D) : GG09Data x d n S hn g sigma nu D M :=by
 refine {
  axisBorel:=fun i=>(D.charts.axis_closed i).measurableSet
  domainAxisBorel:=fun i=>(D.charts.chart i).domain_open.measurableSet.inter (D.charts.axis_closed i).measurableSet
  euclideanAxisNull:=?_
  gramSmooth:=fun i=>(selected_realGram_smooth_positive x d n S hn g D M i).1
  gramPositive:=fun i=>(selected_realGram_smooth_positive x d n S hn g D M i).2
  compactExhaustion:=actual_bounded_compact_exhaustion x d n S hn g D M
  gramAxisNull:=actual_exhaustion_axis_null x d n S hn g D M
  normalizedAxisNull:=actual_normalized_chart_axis_null x d n S hn g D M
  seamAxis:=actual_seam_axis_iff x d n S hn D
  seamGramNull:=fun a=>(actual_seam_Gram_null_and_slots x d n S hn g D M a).1
  incomingSelected:=selected_actual_metric_volume x d n S hn g D M
  incomingPhysical:=fun center=>⟨(actual_normalized_gram_measure x d n S hn center).symm,
    actual_normalized_gram_axis_null x d n S hn center⟩
  outgoingSigma:=exactR013Outgoing727_sigma_axis x d n S hn k g sigma nu W V phys
  outgoingNu:=exactR013Outgoing727_nu_axis x d n S hn k g sigma nu W V phys }
 intro i
 exact gg09_1048_raw_axis_volume x d n S
  (_root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.FieldTransport809.normalized809Origin x d n S (D.charts.finite.index i))
#print axioms GG09Data.ofSameWitness
end KnotHolonomy.ContractRevision20261117.SourceForward0306
