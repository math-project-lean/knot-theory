import Selected1061QuotientNullV2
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
theorem actual_seam_axis_iff (hn:0<n) (D:GG07Data x d n S hn)
 (a:D.native.Arrow) (y:E4) (hy:y∈D.native.arrowDomain a) :
 y∈D.charts.axis (D.native.sourceChart a) ↔
 D.native.arrow a y∈D.charts.axis (D.native.targetChart a) :=by
 have hs:=D.native.arrowDomain_subset a hy
 have ht:=D.native.arrow_mem a y hy
 rw [←D.charts.axis_exact (D.native.sourceChart a) y hs,
  ←D.charts.axis_exact (D.native.targetChart a) (D.native.arrow a y) ht]
 have eq:=D.native.arrow_projection a y hy
 exact (congrArg (fun p=>p∈actualTwoCapDivisor x d S.completion) eq).symm.to_iff

theorem actual_seam_Gram_null_and_slots (hn:0<n)
 (g:∀_z:CapFilledCarrier x d n,E4→L[ℝ]E4→L[ℝ]ℝ)
 (D:GG07Data x d n S hn) (M:GG08Data x d n S hn g D) (a:D.native.Arrow) :
 (((volume:Measure E4).restrict (D.charts.chart (D.native.sourceChart a)).domain).withDensity
  (gg09_1048GramDensity (M.metric.tensor (D.native.sourceChart a))))
  (D.native.arrowDomain a∩D.native.arrow a ⁻¹' D.charts.axis (D.native.targetChart a))=0 ∧
 (∀y∈D.native.arrowDomain a,∀u v:E4,
  M.metric.tensor (D.native.targetChart a) (D.native.arrow a y)
   (D.native.derivative a y u) (D.native.derivative a y v)=
  M.metric.tensor (D.native.sourceChart a) y u v) :=by
 refine ⟨?_,M.metric.arrow_covariant a⟩
 apply measure_mono_null _ (actual_exhaustion_axis_null x d n S hn g D M (D.native.sourceChart a))
 intro y hy
 exact (actual_seam_axis_iff x d n S hn D a y hy.1).mpr hy.2
#print axioms actual_seam_axis_iff
#print axioms actual_seam_Gram_null_and_slots
end GG09Selected1061
end KnotHolonomy.ContractRevision20261117.SourceForward0306
