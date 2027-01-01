import Outgoing809Regular
import Outgoing809Register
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
open SourceActualCapCyclicCover


/-- The actual covering sheet with the original projection. Order one does not
replace the ambient cyclic cover; it records this particular injective sheet. -/
def actual966ChartAtRegular (hn:0<n) (e:CapCyclicComplementCover x d n)
 (hm:capCoverInclusion x d n e∈actual962FullPiece x d n):
 Native949ChartData (ActualTwoCapAttachment x d S.completion) where
 domain:=actual966Domain x d n hn e hm
 domain_open:=actual966_domain_open x d n hn e hm
 projection:=actual962SameX x d n S hn ⟨_,hm⟩
 projection_continuous:=(actual966_projection_data x d n S hn e hm).1
 projection_open:=(actual966_projection_data x d n S hn e hm).2.1
 order:=1
 order_pos:=by decide
 deck:=fun _=>id
 deck_mem:=fun _ _ h=>h
 deck_zero:=fun _ _=>rfl
 deck_add:=fun _ _ _ _=>rfl
 deck_projection:=fun _ _ _=>rfl
 projection_fibres:=by
   intro a b ha hb
   constructor
   · intro eq
     exact ⟨0,(actual966_projection_data x d n S hn e hm).2.2.1 ha hb eq⟩
   · rintro ⟨_,eq⟩
     exact congrArg _ eq
 deck_smooth:=fun _=>contDiffOn_id
 deckDerivative:=fun _ _=>ContinuousLinearEquiv.refl ℝ E4
 deckDerivative_eq:=by
   intro g y hy
   exact ((hasFDerivAt_id y).hasFDerivWithinAt.fderivWithin ((actual966_domain_open x d n hn e hm).uniqueDiffOn y hy)).symm

/-- The original filled carrier is literally a cover-point or an axis-point. -/
def actual966ChartAt (hn:0<n) (q:actual962FullPiece x d n):
 Native949ChartData (ActualTwoCapAttachment x d S.completion) :=
 match q with
 | ⟨.inl e,hm⟩=>actual966ChartAtRegular x d n S hn e hm
 | ⟨.inr a,hm⟩=>actual962ChartAtAxis x d n S hn a hm

theorem actual966_native_hit (hn:0<n) (q:actual962FullPiece x d n):
 let C:=actual966ChartAt x d n S hn q
 ∃v∈C.domain,C.projection v=Geometry.GP942.Rescue809.outgoingInclusion x d S.completion
  ⟨(capBranchedProjection x d n q.val).val,q.property⟩:=by
 rcases q with ⟨e|a,hm⟩
 · exact (actual966_projection_data x d n S hn e hm).2.2.2
 · exact actual962_chart_covers_center x d n S hn ⟨.inr a,hm⟩ rfl

/-- Every point in the whole actual open outgoing cap is hit by the named family. -/
theorem actual966_outgoing_covering_family (hn:0<n) (y:capAttachmentBall x d):
 ∃q:actual962FullPiece x d n,∃v∈(actual966ChartAt x d n S hn q).domain,
  (actual966ChartAt x d n S hn q).projection v=Geometry.GP942.Rescue809.outgoingInclusion x d S.completion y:=by
 let b:ClosedBall4:=⟨y.val,Metric.ball_subset_closedBall y.property⟩
 obtain ⟨r,hr⟩:=SourceCapProjectionMatchingNeighborhood.capBranchedProjection_surjective x d n b
 have hm:r∈actual962FullPiece x d n:=by change (capBranchedProjection x d n r).val∈capAttachmentBall x d;rw [hr];exact y.property
 let q:actual962FullPiece x d n:=⟨r,hm⟩
 have hy:(⟨(capBranchedProjection x d n q.val).val,q.property⟩:capAttachmentBall x d)=y:=by
   apply Subtype.ext
   change (capBranchedProjection x d n r).val=y.val
   rw [hr]
 obtain ⟨v,hv,h⟩:=actual966_native_hit x d n S hn q
 exact ⟨q,v,hv,h.trans (congrArg _ hy)⟩
#print axioms actual966_outgoing_covering_family
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.Outgoing809
