import Registry809Core
import Incoming809PhysicalV2
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.Incoming809
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Registry809
noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
open Set Function Filter Topology MeasureTheory Manifold Bundle
open scoped Topology ENNReal Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Incoming809
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry Geometry.GG02 Geometry.GG01 Geometry.GG13 Geometry.GG25Canonical
open KnotHolonomy.ContractRevision20261111.SourceActualTwoCapMetricMeasure013
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.Geometry.SeifertRadialPushIn (ClosedBall4)
open KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts SourceOpenCollarGluing
open SourceCapBranchedCarrier SourceCapFullDiskTransition SourceCapFilledChartedSpace SourceCapFilledSmoothManifold
open SourceCapFilledDeckSmooth SourceCapMetricBoundaryCoverage
open SourceFiniteCoverQuotientMeasure SourceCornerChartMeasure SourceCapMatchedCollarMetric
open SourceActualCapQuotientNeighborhood
open KnotHolonomy.ContractRevision20261110
open SourceActualCapAttachment SourceActualIncomingUnknotCollar001
open SourceActualTwoCapGluing001 SourceActualTwoCapShrunkCover SourceActualTwoCapComplement
open SourceActualTwoCapMeasurePartition SourceActualIncomingMetricWindows001
open SourceActualIncomingPhysicalMeasure001 SourceActualIncomingMetricDescent001
open SourceActualTwoCapMetricPieces001 SourceActualCapOrdinaryMetric001
open SourceActualTwoCapMetricRefinement002
open KnotHolonomy.ContractRevision20261111
open SourceActualTwoCapMeasureTransport001 SourceActualOutgoingMeasureSeam004
open SourceActualIncomingMeasureSeam005 SourceActualTwoCapDirectFiniteMeasure001
open SourceActualTwoCapActualPhysicalMeasure006

open SourceActualIncomingBallNative001 SourceActualIncomingMetricDeck001 SourceActualIncomingGlobalMetric001
open SourceActualIncomingNativeCapGauge001 SourceActualIncomingNativeDeckIsotropy001
open SourceActualIncomingNativeCapDescent001 SourceActualTwoCapPieceDiffeomorph001
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n (x.omega : ℝ))
local instance : MeasurableSpace (CapFilledCarrier x d n) := borel _
local instance : BorelSpace (CapFilledCarrier x d n) := ⟨rfl⟩

open SourceCapFilledCompact SourceCapFilledHausdorff SourceCapBranchedTopology SourceActualCapEvenlyCovered
open KnotHolonomy.ContractRevision20261110.SourceActualCapProjectionMetric001
open UniformSpace
local instance (G:Completion.Geometry d.disk) : TopologicalSpace (ActualTwoCapAttachment x d G) := originalNativeFilledAttachmentTopology x d G
local instance : MeasurableSpace (ActualTwoCapComplement x d S.completion) :=
  inferInstanceAs (MeasurableSpace ↥(actualTwoCapComplementOpen x d S.completion))
local instance : BorelSpace (ActualTwoCapComplement x d S.completion) :=
  inferInstanceAs (BorelSpace ↥(actualTwoCapComplementOpen x d S.completion))
open SourceActualTwoCapDivisor001


open GG01 GG25Canonical GG13 GG13CoverNative ASDNormalConventions

open GC03
open Geometry.GP01 KnotHolonomy.Geometry Completion
open KnotHolonomy.ContractRevision20261020 NativeEndParameterGeometry
open KnotHolonomy.Dots.Development.SingularAnalysis NormalCone
open KnotHolonomy.FullContracts20261013 ASDGeometry
open Geometry.GG17 Geometry.GG13CoverNative Geometry.GG20 Geometry.GG24
set_option allowUnsafeReducibility true in
attribute [local reducible] IncomingNativeFilledSeam ActualOutgoingFilledSeam
set_option warn.classDefReducibility false in
attribute [local instance] incomingNativeSeamTopology
open KnotHolonomy.ContractRevision20261020.NativeNormalCoverMetricRegularity
open SourceActualCapInteriorModel SourceActualCapInteriorMembership
set_option allowUnsafeReducibility true in
attribute [local reducible] punctBox axisPlane axisBox fullDisk
open KnotHolonomy.FullContracts20261013.ASDAdjoint


open SourceActualIncomingMetricDeck001 SourceActualIncomingBallCover001

def incoming949Chart (hn:0<n) (center:incomingCapBall) :
 Native949ChartData (ActualTwoCapAttachment x d S.completion) where
 domain:=(incoming863InverseChart center).source
 domain_open:=(incoming863InverseChart center).open_source
 projection:=incoming949Projection x d n S center
 projection_continuous:=incoming949_projection_continuous x d n S center
 projection_open:=incoming949_projection_open x d n S hn center
 order:=n
 order_pos:=hn
 deck:=fun g=>actual958AmbientCLE n g
 deck_mem:=fun g u hu=>original958_incoming_finite_deck_mem n center g u hu
 deck_zero:=fun u _=>actual958_zero_apply n u
 deck_add:=fun g h u _=>actual958_add_apply n hn g h u
 deck_projection:=fun g u hu=>original958_incoming_finite_projection x d n S hn center g u hu
 projection_fibres:=fun u v hu hv=>original958_incoming_finite_fibre x d n S hn center u v hu hv
 deck_smooth:=fun g=>(actual958_smooth n g).contDiffOn
 deckDerivative:=fun g _=>actual958AmbientCLE n g
 deckDerivative_eq:=fun g u hu=>actual958_derivative n g _ (incoming863InverseChart center).open_source u hu

theorem incoming949_chart_positive_deck (hn:0<n) (center:incomingCapBall)
 (g:ZMod n) (z:E4) :
 0<((incoming949Chart x d n S hn center).deckDerivative g z).toLinearMap.det :=
 actual958_deck_det_pos n g

theorem incoming949_chart_whole_piece (hn:0<n) (center:incomingCapBall) :
 (incoming949Chart x d n S hn center).projection '' (incoming949Chart x d n S hn center).domain =
 range (Geometry.GP942.Rescue809.incomingInclusion x d S.completion) :=
 incoming949_projection_range x d n S hn center
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Incoming809
