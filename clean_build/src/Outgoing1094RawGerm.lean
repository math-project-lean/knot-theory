import Outgoing1094RawPointV6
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

theorem outgoing1094_source_corner_target (hn:0<n) (q:actual962FullPiece x d n) (y:E4)
 (hy:y∈(actual962Chart x d n hn q).source):
 let :=capFilledChartedSpace x d n hn
 y∈cornerChartTarget (𝓡∂4) q.val :=by
 let :=capFilledChartedSpace x d n hn
 let :=capFilledIsManifold x d n hn
 let :=capInteriorEuclideanChartedSpace x d n hn
 let r:=actual962Interior x d n hn q
 change y∈(Repair809.outgoing870InverseChartPartial x d n hn r).source at hy
 rw [Repair809.outgoing870_inverse_chart_source] at hy
 change y∈(extChartAt 𝓘(ℝ,E4) r).target at hy
 exact ⟨(𝓡∂4).symm y,hy.2.2.1,
  (SourceInteriorEuclideanCharts.modelInteriorChart (𝓡∂4)).right_inv hy.2.1⟩

theorem outgoing1094_raw_corner_germ (hn:0<n) (q:actual962FullPiece x d n) (y:E4)
 (hy:y∈(actual962Chart x d n hn q).source):
 let :=capFilledChartedSpace x d n hn
 (actual962Chart x d n hn q:E4→CapFilledCarrier x d n)=ᶠ[nhds y]cornerChartPoint (𝓡∂4) q.val :=by
 let :=capFilledChartedSpace x d n hn
 filter_upwards [(actual962Chart x d n hn q).open_source.mem_nhds hy] with z hz
 exact outgoing1094_raw_corner_point x d n hn q z hz

theorem outgoing1094_raw_corner_derivative (hn:0<n) (q:actual962FullPiece x d n) (y:E4)
 (hy:y∈(actual962Chart x d n hn q).source):
 let :=capFilledChartedSpace x d n hn
 mfderiv 𝓘(ℝ,E4) (𝓡∂4) (actual962Chart x d n hn q) y=
 mfderiv 𝓘(ℝ,E4) (𝓡∂4) (cornerChartPoint (𝓡∂4) q.val) y :=by
 let :=capFilledChartedSpace x d n hn
 exact (outgoing1094_raw_corner_germ x d n hn q y hy).mfderiv_eq
#print axioms outgoing1094_source_corner_target
#print axioms outgoing1094_raw_corner_germ
#print axioms outgoing1094_raw_corner_derivative
end KnotHolonomy.ContractRevision20261117.SourceForward0306
