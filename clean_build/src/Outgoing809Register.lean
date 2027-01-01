import Outgoing809Smooth
import Outgoing809Partial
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

local instance (G:Completion.Geometry d.disk) : TopologicalSpace (ActualTwoCapAttachment x d G) := originalNativeFilledAttachmentTopology x d G
open Classical in
def actual962RuntimeDerivative (hn:0<n) (q:actual962FullPiece x d n)
 (fixed:capFilledPositiveDeck x d n q.val=q.val) (a:ZMod n) (z:E4):E4≃L[ℝ]E4:=
 let U:=actual962NativeDomain x d n hn q
 let action:=actual962Deck x d n hn q
 let P:=native950DeckPartial U (actual962_native_domain_open x d n hn q fixed) action
   (fun g v h=>(actual962_deck_readback x d n hn q fixed g v h).2)
   (actual962_deck_zero x d n hn q) (actual962_deck_add x d n hn q fixed)
   (actual962_deck_smooth x d n hn q fixed) a
 if hz:z∈U then native950DerivativeEquiv P (actual962_deck_smooth x d n hn q fixed a)
   (actual962_deck_smooth x d n hn q fixed (-a)) z hz
 else ContinuousLinearEquiv.refl ℝ _

theorem actual962_derivative_eq (hn:0<n) (q:actual962FullPiece x d n)
 (fixed:capFilledPositiveDeck x d n q.val=q.val) (a:ZMod n) (z:E4)
 (hz:z∈actual962NativeDomain x d n hn q):
 (actual962RuntimeDerivative x d n hn q fixed a z).toContinuousLinearMap=
 fderivWithin ℝ (actual962Deck x d n hn q a) (actual962NativeDomain x d n hn q) z:=by
 rw [fderivWithin_of_isOpen (actual962_native_domain_open x d n hn q fixed) hz]
 simp only [actual962RuntimeDerivative,dite_eq_left hz]
 rfl

def actual962OriginalChart (hn:0<n) (q:actual962FullPiece x d n)
 (fixed:capFilledPositiveDeck x d n q.val=q.val):Native949ChartData (ActualTwoCapAttachment x d S.completion) where
 domain:=actual962NativeDomain x d n hn q
 domain_open:=actual962_native_domain_open x d n hn q fixed
 projection:=actual962SameX x d n S hn q
 projection_continuous:=actual962_sameX_continuous x d n S hn q fixed
 projection_open:=actual962_sameX_open x d n S hn q fixed
 order:=n
 order_pos:=hn
 deck:=actual962Deck x d n hn q
 deck_mem:=fun g v hv=>(actual962_deck_readback x d n hn q fixed g v hv).2
 deck_zero:=actual962_deck_zero x d n hn q
 deck_add:=actual962_deck_add x d n hn q fixed
 deck_projection:=actual962_sameX_deck_invariant x d n S hn q fixed
 projection_fibres:=actual962_sameX_fibres x d n S hn q fixed
 deck_smooth:=actual962_deck_smooth x d n hn q fixed
 deckDerivative:=actual962RuntimeDerivative x d n hn q fixed
 deckDerivative_eq:=actual962_derivative_eq x d n hn q fixed

theorem actual962_chart_covers_center (hn:0<n) (q:actual962FullPiece x d n)
 (fixed:capFilledPositiveDeck x d n q.val=q.val):
 let D:=actual962OriginalChart x d n S hn q fixed
 ∃v∈D.domain,D.projection v=Geometry.GP942.Rescue809.outgoingInclusion x d S.completion
  ⟨(capBranchedProjection x d n q.val).val,q.property⟩:=by
 intro D
 let j:=actual962Chart x d n hn q
 have ht:q.val∈j.target:=actual962_center_target x d n hn q
 have hi:j (j.symm q.val)=q.val:=j.right_inv ht
 refine ⟨j.symm q.val,⟨j.map_target ht,?_⟩,?_⟩
 · change j (j.symm q.val)∈actual962AxisWindow x d n hn q
   rw [hi];exact (actual962_window_data x d n hn q fixed).2.1
 · change Geometry.GP942.Rescue809.outgoingInclusion x d S.completion (actual962PiecePoint x d n q (j (j.symm q.val)))=_
   rw [hi];congr 1;exact Subtype.ext (actual962_piece_point_val x d n q q.property)

def actual962ChartAtAxis (hn:0<n) (a:_) (hm:(Sum.inr a:CapFilledCarrier x d n)∈actual962FullPiece x d n):
 Native949ChartData (ActualTwoCapAttachment x d S.completion):=
 actual962OriginalChart x d n S hn ⟨_,hm⟩ rfl
#print axioms actual962ChartAtAxis
#print axioms actual962_chart_covers_center
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.Outgoing809
