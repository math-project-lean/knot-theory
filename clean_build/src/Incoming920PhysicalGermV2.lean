import Incoming909ActualChartJacobian

import Incoming920ProjectionV3
noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology MeasureTheory Manifold Bundle
open scoped Topology ENNReal Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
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
open SourceActualTwoCapActualPhysicalMeasure006 SourceActualTwoCapPieceDiffeomorph001

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n (x.omega : ℝ))
local instance : MeasurableSpace (CapFilledCarrier x d n) := borel _
local instance : BorelSpace (CapFilledCarrier x d n) := ⟨rfl⟩

open KnotHolonomy.Dots.Development.SingularAnalysis NormalCone
open ASDGeometry ASDAdjoint
open GG13 GG17 GG13CoverNative
open SourceNativeDiskWinding SourceNativeDiskRadial SourceNativeProductAngleCover SourceCapLocalNativeLift
open SourceActualSeifertCap
open GG01 GG25Canonical ASDNormalConventions
open SourceCapBranchedTopology SourceActualCapNormalCharts SourceActualCapLocalNativeTube
open SourceCapNativeTubeDiffeomorph SourceCapHalfspaceModel SourceActualCapContractibleCharts

set_option allowUnsafeReducibility true in
attribute [local reducible] ActualOutgoingFilledSeam ActualOutgoingFilledSeam punctBox axisPlane axisBox fullDisk
set_option warn.classDefReducibility false in
attribute [local instance] incomingNativeSeamTopology


open SourceActualCapNativeCoverTransition SourceFiniteFourier
open SourceActualIncomingMetricDeck001


open SourceActualIncomingUnknotCollar001





open KnotHolonomy.ContractRevision20261109.SourceUnknotNormalCoordinates
open SourceActualIncomingBallNative001 SourceOpenCollarGluing


open SourceActualIncomingMetricDeck001

open SourceActualIncomingGlobalMetric001

open KnotHolonomy.ContractRevision20261109.SourceUnknotNormalCoordinates
open SourceActualIncomingBallNative001
open SourceOpenInclusionSmooth001 SourceActualIncomingCoverDerivative001
open GC03


theorem incoming920_physical_germ (center:incomingCapBall)
 (P:OpenPartialHomeomorph (Coord 4) (Coord 4)) (y:Coord 4)
 (hy:y∈P.source)
 (hj:P y∈(incoming872CoordinateChart center original891TargetFrame).source) :
 ((fun v=>(incomingNativeBallMap n v).val) ∘
   native895Forward original891SourceFrame P (incoming872CoordinateChart center original891TargetFrame))
   =ᶠ[𝓝 (original891SourceFrame y)] incoming920PhysicalProjection n P := by
 let j:=incoming872CoordinateChart center original891TargetFrame
 let e:=original891TargetFrame
 have hc':ContinuousAt (fun z=>P (e.symm z)) (e y) := by
   have hp:ContinuousAt P (e.symm (e y)) := by
     rw [e.symm_apply_apply]
     exact P.continuousOn.continuousAt (P.open_source.mem_nhds hy)
   have hh:=hp.comp (e.symm.continuous.continuousAt (x:=e y))
   simpa only [Function.comp_def] using hh
 have near:∀ᶠ z in 𝓝 (e y),P (e.symm z)∈j.source :=
   hc'.preimage_mem_nhds (j.open_source.mem_nhds (by simpa only [e.symm_apply_apply] using hj))
 filter_upwards [near] with z hz
 change incomingNativeCover n (j (P (e.symm z))).val =
   incomingNativeCover n (e (P (e.symm z)))
 rw [incoming909_chart_value center _ hz]
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
