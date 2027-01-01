import Original1092SameC0Axis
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


def outgoing1093Region (hn:0<n) (q:actual962FullPiece x d n):Set (CapFilledCarrier x d n):=
 actual962AxisWindow x d n hn q ∩
  (fun z=>Geometry.GP942.Rescue809.outgoingInclusion x d S.completion
    (actual962PiecePoint x d n q z)) ⁻¹' (outgoing809SignData x d n S hn q).base

def outgoing1093Physical (hn:0<n) (q:actual962FullPiece x d n):E4→CapFilledCarrier x d n:=
 let data:=outgoing809SignData x d n S hn q
 let R:=retained950NativeGauge (actual950OutgoingWeight x d n hn q data.center)
 actual962Chart x d n hn q ∘ R.symm

theorem outgoing1093_region_open (hn:0<n) (q:actual962FullPiece x d n)
 (fixed:capFilledPositiveDeck x d n q.val=q.val):IsOpen (outgoing1093Region x d n S hn q):=by
 have hu:actual962AxisWindow x d n hn q⊆actual962FullPiece x d n:=
  fun _ hz=>((actual962_window_data x d n hn q fixed).2.2.1 hz).2
 have hc:= (Geometry.GP942.Rescue809.outgoingInclusion_open x d S.completion).continuous.comp_continuousOn
  ((actual962_piece_point_continuous x d n q).mono hu)
 exact hc.isOpen_inter_preimage (actual962_window_data x d n hn q fixed).1
  (outgoing809SignData x d n S hn q).base.isOpen

theorem outgoing1093_region_saturated (hn:0<n) (q:actual962FullPiece x d n)
 (fixed:capFilledPositiveDeck x d n q.val=q.val):
 capBranchedProjection x d n ⁻¹' (capBranchedProjection x d n '' outgoing1093Region x d n S hn q)=
 outgoing1093Region x d n S hn q :=by
 ext z
 constructor
 · rintro ⟨a,ha,he⟩
   have hz:z∈actual962AxisWindow x d n hn q:=by
    rw [←outgoing1092_axis_saturation x d n hn q fixed]
    exact ⟨a,ha.1,he⟩
   have pe:actual962PiecePoint x d n q z=actual962PiecePoint x d n q a:=by
    apply Subtype.ext
    rw [actual962_piece_point_val x d n q ((actual962_window_data x d n hn q fixed).2.2.1 hz).2,
     actual962_piece_point_val x d n q ((actual962_window_data x d n hn q fixed).2.2.1 ha.1).2]
    exact congrArg Subtype.val he.symm
   refine ⟨hz,?_⟩
   change Geometry.GP942.Rescue809.outgoingInclusion x d S.completion (actual962PiecePoint x d n q z)∈(outgoing809SignData x d n S hn q).base
   rw [pe]
   exact ha.2
 · intro hz;exact ⟨z,hz,rfl⟩
#print axioms outgoing1093_region_open
#print axioms outgoing1093_region_saturated
end KnotHolonomy.ContractRevision20261117.SourceForward0306
