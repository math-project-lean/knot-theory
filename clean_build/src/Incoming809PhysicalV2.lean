import Incoming809ProjectionV2
import Incoming809Group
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

open Geometry.GG02

theorem original958_incoming_finite_fibre (hn:0<n) (center:incomingCapBall) (u v:E4)
 (hu:u∈(incoming863InverseChart center).source) (hv:v∈(incoming863InverseChart center).source):
 incoming949Projection x d n S center u=incoming949Projection x d n S center v ↔
 ∃ a:ZMod n, actual958Ambient n a u=v:=by
 let j:=incoming863InverseChart center
 have hu':(j u).val=u:=(incoming949_chart_exact center).2.2 _ hu
 have hv':(j v).val=v:=(incoming949_chart_exact center).2.2 _ hv
 change Geometry.GP942.Rescue809.incomingInclusion x d S.completion _=Geometry.GP942.Rescue809.incomingInclusion x d S.completion _ ↔ _
 rw [(Geometry.GP942.Rescue809.incomingInclusion_open x d S.completion).injective.eq_iff]
 change incomingNativeBallMap n (j u)=incomingNativeBallMap n (j v) ↔ _
 rw [eq_comm,actual958_orbits n hn (j u) (j v),hu',hv']

theorem original958_incoming_finite_deck_mem (center:incomingCapBall) (a:ZMod n) (u:E4)
 (hu:u∈(incoming863InverseChart center).source):
 actual958Ambient n a u∈(incoming863InverseChart center).source:=by
 let j:=incoming863InverseChart center
 have h:(j u).val=u:=(incoming949_chart_exact center).2.2 _ hu
 rw [(incoming949_chart_exact center).1,←h]
 exact actual958_preserves_ball n a (j u)

theorem original958_incoming_finite_projection (hn:0<n) (center:incomingCapBall) (a:ZMod n) (u:E4)
 (hu:u∈(incoming863InverseChart center).source):
 incoming949Projection x d n S center (actual958Ambient n a u)=incoming949Projection x d n S center u :=
 ((original958_incoming_finite_fibre x d n S hn center u _ hu (original958_incoming_finite_deck_mem n center a u hu)).mpr ⟨a,rfl⟩).symm
#print axioms original958_incoming_finite_projection
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Incoming809
