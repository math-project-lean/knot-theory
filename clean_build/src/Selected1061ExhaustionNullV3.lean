import Selected1061CompactBoundsV2
import Null1061API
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
namespace GG09Selected1061
open SourceCornerChartMeasure SourceChartMetricDensity SourceActualIncomingBallDensity001
open SourceActualIncomingPhysicalMeasure001 SourceActualIncomingBallNative001 Incoming809
local instance : MeasurableSpace incomingCapBall := borel _
local instance : BorelSpace incomingCapBall := ⟨rfl⟩
theorem actual_compact_axis_integral_zero (hn:0<n)
 (g:∀_z:CapFilledCarrier x d n,E4→L[ℝ]E4→L[ℝ]ℝ)
 (D:GG07Data x d n S hn) (M:GG08Data x d n S hn g D) (i:Fin D.charts.finite.size)
 (K:Set E4) (hc:IsCompact K) (hs:K⊆(D.charts.chart i).domain) :
 (volume.withDensity (gg09_1048GramDensity (M.metric.tensor i))) (K∩D.charts.axis i)=0 :=by
 obtain ⟨B,_,bound⟩:=actual_compact_Gram_bound x d n S hn g D M i K hc hs
 have mz:volume (K∩D.charts.axis i)=0:=measure_mono_null Set.inter_subset_right
  (gg09_1048_raw_axis_volume x d n S
   (_root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.FieldTransport809.normalized809Origin x d n S (D.charts.finite.index i)))
 have meas:MeasurableSet (K∩D.charts.axis i):=hc.measurableSet.inter (D.charts.axis_closed i).measurableSet
 rw [withDensity_apply _ meas]
 apply le_antisymm _ bot_le
 calc
  (∫⁻y in K∩D.charts.axis i,gg09_1048GramDensity (M.metric.tensor i) y) ≤
    ∫⁻_y in K∩D.charts.axis i,ENNReal.ofReal B :=by
     apply lintegral_mono_ae
     filter_upwards [ae_restrict_mem meas] with y hy
     exact ENNReal.ofReal_le_ofReal (bound y hy.1).2
  _ = 0 :=by simp only [lintegral_const,Measure.restrict_apply_univ,mz,mul_zero]

theorem actual_exhaustion_axis_null (hn:0<n)
 (g:∀_z:CapFilledCarrier x d n,E4→L[ℝ]E4→L[ℝ]ℝ)
 (D:GG07Data x d n S hn) (M:GG08Data x d n S hn g D) (i:Fin D.charts.finite.size) :
 (((volume:Measure E4).restrict (D.charts.chart i).domain).withDensity
   (gg09_1048GramDensity (M.metric.tensor i))) (D.charts.axis i)=0 :=by
 obtain ⟨K,hc,hs,cover⟩:=actual_domain_compact_cover x d n S hn D i
 have localnull:=fun m=>actual_compact_axis_integral_zero x d n S hn g D M i (K m) (hc m) (hs m)
 have uni:(⋃m,K m∩D.charts.axis i)=(D.charts.chart i).domain∩D.charts.axis i:=by
  rw [←Set.iUnion_inter,cover]
 have total:=measure_iUnion_null localnull
 rw [uni] at total
 rw [←restrict_withDensity (D.charts.chart i).domain_open.measurableSet,
  Measure.restrict_apply (D.charts.axis_closed i).measurableSet]
 simpa only [Set.inter_comm] using total
#print axioms actual_compact_axis_integral_zero
#print axioms actual_exhaustion_axis_null
end GG09Selected1061
end KnotHolonomy.ContractRevision20261117.SourceForward0306
