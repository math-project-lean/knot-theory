import Outgoing809Orbit
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Incoming809
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Registry809
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.Repair809
noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.Outgoing809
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

def actual962FullPiece : TopologicalSpace.Opens (CapFilledCarrier x d n) :=
 ⟨(fun q=>(capBranchedProjection x d n q).val) ⁻¹' (capAttachmentBall x d:Set E4),
  (capAttachmentBall x d).isOpen.preimage (continuous_subtype_val.comp (capBranchedProjection_continuous x d n))⟩

def actual962Interior (hn:0<n) (q:actual962FullPiece x d n):capInteriorOpen x d n hn:=
 ⟨q.val,capInteriorOpen_of_norm_lt_one x d n hn q.val (by
   have h:(capBranchedProjection x d n q.val).val∈Metric.ball (0:E4) 1:=q.property
   simpa only [Metric.mem_ball,dist_zero_right] using h)⟩

def actual962Chart (hn:0<n) (q:actual962FullPiece x d n):OpenPartialHomeomorph E4 (CapFilledCarrier x d n):=
 letI:=capFilledChartedSpace x d n hn
 (outgoing870InverseChartPartial x d n hn (actual962Interior x d n hn q)).toOpenPartialHomeomorph

theorem actual962_center_target (hn:0<n) (q:actual962FullPiece x d n):
 q.val∈(actual962Chart x d n hn q).target:=by
 letI:=capFilledChartedSpace x d n hn
 let r:=actual962Interior x d n hn q
 change r.val∈(outgoing870InverseChartPartial x d n hn r).target
 rw [←outgoing874_coordinate_range]
 exact ⟨outgoing870CoordinateCenter x d n hn r,outgoing870_coordinate_center x d n hn r⟩

theorem actual962_original_open (hn:0<n):IsOpenMap (capBranchedProjection x d n):=by
 letI:=capFilledChartedSpace x d n hn
 exact actual962_projection_open (capBranchedProjection x d n) (capFilledPositiveDeck x d n) n
   (capFilledPositiveDeck_smooth x d n hn).continuous (originalCapProjection_isQuotientMap x d n hn)
   (originalFullCapProjection_fiber_iff_orbit x d n hn)

def actual962AxisWindow (hn:0<n) (q:actual962FullPiece x d n):Set (CapFilledCarrier x d n):=
 actual962Window (capFilledPositiveDeck x d n) n ((actual962Chart x d n hn q).target ∩ actual962FullPiece x d n)

theorem actual962_window_data (hn:0<n) (q:actual962FullPiece x d n)
 (fixed:capFilledPositiveDeck x d n q.val=q.val):
 IsOpen (actual962AxisWindow x d n hn q) ∧ q.val∈actual962AxisWindow x d n hn q ∧
 actual962AxisWindow x d n hn q ⊆ (actual962Chart x d n hn q).target ∩ actual962FullPiece x d n ∧
 ∀ k:ℕ, MapsTo ((capFilledPositiveDeck x d n)^[k]) (actual962AxisWindow x d n hn q) (actual962AxisWindow x d n hn q):=by
 letI:=capFilledChartedSpace x d n hn
 let F:=capFilledPositiveDeck x d n
 let U:=(actual962Chart x d n hn q).target ∩ (actual962FullPiece x d n:Set _)
 have hu:IsOpen U:=(actual962Chart x d n hn q).open_target.inter (actual962FullPiece x d n).isOpen
 have hp:∀w,F^[n] w=w:=capFilledPositiveDeck_iterate_period x d n
 exact ⟨actual962_window_open F (capFilledPositiveDeck_smooth x d n hn).continuous n U hu,
    actual962_fixed_center F n ⟨actual962_center_target x d n hn q,q.property⟩ fixed,
    actual962_window_subset F hn U,fun k _ hw=>actual962_window_invariant F n hn hp U k hw⟩

theorem actual962_genuine_axis_window (hn:0<n) (a:_) (hm:(Sum.inr a:CapFilledCarrier x d n)∈actual962FullPiece x d n):
 let q:actual962FullPiece x d n:=⟨Sum.inr a,hm⟩
 q.val∈actual962AxisWindow x d n hn q:=by
 intro q
 exact (actual962_window_data x d n hn q rfl).2.1
#print axioms actual962_genuine_axis_window
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.Outgoing809
