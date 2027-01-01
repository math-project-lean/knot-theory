import Incoming1090FieldsV2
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

open Incoming809
theorem incoming1090_native_Q_readback (hn:0<n)
 (g:∀_z:CapFilledCarrier x d n,E4→L[ℝ]E4→L[ℝ]ℝ)
 (D:GG07Data x d n S hn) (M:GG08Data x d n S hn g D)
 (i:Fin D.charts.finite.size) (center:incomingCapBall)
 (hi:D.charts.finite.index i=Sum.inr (Sum.inl center)) :
 actualNormalizedChartGram x d n S hn g D M i=
 actualIncomingMeasureOnX x d S.completion (incoming1089SelectedGram x d n S hn g D M i center) :=by
 obtain ⟨ord,dom,proj⟩:=incoming1090_selected_fields x d n S hn D i center hi
 let lam:Measure E4:=((volume:Measure E4).restrict (D.charts.chart i).domain).withDensity
  (gg09_1048GramDensity (M.metric.tensor i))
 let j:=incoming863InverseChart center
 let inc:=Geometry.GP942.Rescue809.incomingInclusion x d S.completion
 have hinc:Measurable inc:=(Geometry.GP942.Rescue809.incomingInclusion_open x d S.completion).continuous.measurable
 have hcov:Measurable (incomingNativeBallMap n):=(incomingNativeBallMap n).continuous.measurable
 have dj:(D.charts.chart i).domain=j.source:=dom.trans (incoming949_chart_exact center).1.symm
 have hj:AEMeasurable j lam:=by
  have raw:AEMeasurable j ((volume:Measure E4).restrict j.source):=
   j.continuousOn.aemeasurable j.open_source.measurableSet
  rw [←dj] at raw
  exact raw.mono_ac (withDensity_absolutelyContinuous _ _)
 have hp:AEMeasurable (D.charts.chart i).projection lam:=
  ((D.charts.chart i).projection_continuous.aemeasurable
   (D.charts.chart i).domain_open.measurableSet).mono_ac (withDensity_absolutelyContinuous _ _)
 apply Measure.ext
 intro B hB
 rw [actualIncomingMeasureOnX_apply]
 change (((D.charts.chart i).order:ℝ≥0∞)⁻¹ • Measure.map (D.charts.chart i).projection lam) B =
  ((n:ℝ≥0∞)⁻¹ • Measure.map (incomingNativeBallMap n) (Measure.map j lam)) (inc ⁻¹' B)
 rw [Measure.smul_apply,Measure.smul_apply,
  Measure.map_apply_of_aemeasurable hp hB,
  Measure.map_apply_of_aemeasurable hcov.aemeasurable (hinc hB),
  Measure.map_apply_of_aemeasurable hj (hcov (hinc hB)),ord,proj]
 rfl
#print axioms incoming1090_native_Q_readback
end KnotHolonomy.ContractRevision20261117.SourceForward0306
