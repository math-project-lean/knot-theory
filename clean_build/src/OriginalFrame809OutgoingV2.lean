import OriginalFrame809OutgoingBaseSign
import OriginalFrame809SignData
noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.OriginalWeight809
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.Outgoing809
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.Reentry983
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Registry809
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
open SourceActualCapCyclicCover




def outgoing809SignData (hn:0<n) (q:actual962FullPiece x d n):Native809SignData
 (actual966ChartAt x d n S hn q) (actual950OutgoingWeight x d n hn q)
 (Geometry.GP942.Rescue809.outgoingInclusion x d S.completion ⟨(capBranchedProjection x d n q.val).val,q.property⟩):=
 Classical.choice (by
  obtain ⟨c,hc,he,V,hV,hp⟩:=actual973_outgoing_base_sign x d n S hn q
  exact ⟨⟨c,hc,he,V,hV,hp⟩⟩)

def outgoing809NormalizedChart (hn:0<n) (q:actual962FullPiece x d n):
 Native949ChartData (ActualTwoCapAttachment x d S.completion):=
 let D:=outgoing809SignData x d n S hn q
 ((actual966ChartAt x d n S hn q).overOriginalOpen D.base D.base.isOpen).reframe
  (retained950NativeGauge (actual950OutgoingWeight x d n hn q D.center)).symm

theorem outgoing809_normalized_center (hn:0<n) (q:actual962FullPiece x d n):
 let D:=outgoing809SignData x d n S hn q
 let a:=actual950OutgoingWeight x d n hn q D.center
 let c:=retained950NativeGauge a D.center
 c∈(outgoing809NormalizedChart x d n S hn q).domain ∧
 (outgoing809NormalizedChart x d n S hn q).projection c=Geometry.GP942.Rescue809.outgoingInclusion x d S.completion
  ⟨(capBranchedProjection x d n q.val).val,q.property⟩ :=by
 intro D a c
 constructor
 · change (retained950NativeGauge a).symm (retained950NativeGauge a D.center)∈(actual966ChartAt x d n S hn q).domain ∧
    (actual966ChartAt x d n S hn q).projection ((retained950NativeGauge a).symm (retained950NativeGauge a D.center))∈D.base
   rw [ContinuousLinearEquiv.symm_apply_apply]
   exact ⟨D.mem,D.center_base⟩
 · change (actual966ChartAt x d n S hn q).projection ((retained950NativeGauge a).symm (retained950NativeGauge a D.center))=_
   rw [ContinuousLinearEquiv.symm_apply_apply]
   exact D.hit

theorem outgoing809_normalized_positive (hn:0<n) (q:actual962FullPiece x d n) (v:E4)
 (hv:v∈(outgoing809NormalizedChart x d n S hn q).domain):
 let D:=outgoing809SignData x d n S hn q
 let a:=actual950OutgoingWeight x d n hn q D.center
 0<axis953Sign a*actual950OutgoingWeight x d n hn q ((retained950NativeGauge a).symm v):=by
 intro D a
 exact D.positive _ hv.1 hv.2
theorem outgoing809_normalized_cover (hn:0<n) (y:capAttachmentBall x d):
 ∃q:actual962FullPiece x d n,∃v∈(outgoing809NormalizedChart x d n S hn q).domain,
  (outgoing809NormalizedChart x d n S hn q).projection v=Geometry.GP942.Rescue809.outgoingInclusion x d S.completion y:=by
 let b:ClosedBall4:=⟨y.val,Metric.ball_subset_closedBall y.property⟩
 obtain ⟨r,hr⟩:=SourceCapProjectionMatchingNeighborhood.capBranchedProjection_surjective x d n b
 have hm:r∈actual962FullPiece x d n:=by change (capBranchedProjection x d n r).val∈capAttachmentBall x d;rw [hr];exact y.property
 let q:actual962FullPiece x d n:=⟨r,hm⟩
 have hy:(⟨(capBranchedProjection x d n q.val).val,q.property⟩:capAttachmentBall x d)=y:=by
   apply Subtype.ext
   change (capBranchedProjection x d n r).val=y.val
   rw [hr]
 obtain ⟨hv,h⟩:=outgoing809_normalized_center x d n S hn q
 exact ⟨q,_,hv,h.trans (congrArg _ hy)⟩
#print axioms outgoing809_normalized_cover
#print axioms outgoing809NormalizedChart
#print axioms outgoing809_normalized_center
#print axioms outgoing809_normalized_positive
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.OriginalWeight809
