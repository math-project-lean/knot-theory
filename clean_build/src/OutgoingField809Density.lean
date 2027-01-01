import OriginalFrame809C0Finite
import Incoming809AllRegularXreg
noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.OutgoingFields809
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.Outgoing809
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.Repair809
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


theorem actual966_nondivisor_iff (hn:0<n) (q:actual962FullPiece x d n) (v:E4)
 (hm:actual962Chart x d n hn q v∈actual962FullPiece x d n):
 actual962SameX x d n S hn q v∉actualTwoCapDivisor x d S.completion ↔
 actual962Chart x d n hn q v∈range (capCoverInclusion x d n):=by
 let j:=actual962Chart x d n hn q
 let b:=actual962PiecePoint x d n q (j v)
 have h:(Geometry.GP942.Rescue809.outgoingInclusion x d S.completion b∈actualTwoCapDivisor x d S.completion) ↔ b.val∈sourceCapDivisor x d:=
   actualTwoCapDivisor_outgoing_readback x d S.completion b
 change (Geometry.GP942.Rescue809.outgoingInclusion x d S.completion b∉actualTwoCapDivisor x d S.completion) ↔ j v∈range (capCoverInclusion x d n)
 rw [not_congr h,show b.val=(capBranchedProjection x d n (j v)).val from actual962_piece_point_val x d n q hm]
 cases he:j v with
 | inl e=>
   exact iff_of_true (capCyclicCoverProjection x d n e).property ⟨e,rfl⟩
 | inr a=>
   apply iff_of_false
   · exact fun h=>h (mem_range_self a)
   · rintro ⟨e,im⟩
     cases im

theorem actual966_dense_on_domain (hn:0<n) (q:actual962FullPiece x d n)
 (U:TopologicalSpace.Opens E4)(sub:∀v∈U,v∈(actual962Chart x d n hn q).source ∧
   actual962Chart x d n hn q v∈actual962FullPiece x d n):
 Dense {v:U | actual962SameX x d n S hn q v.val∉actualTwoCapDivisor x d S.completion}:=by
 apply dense_iff_inter_open.mpr
 intro V ho ne
 let j:=actual962Chart x d n hn q
 let B:Set E4:=Subtype.val '' V
 have ob:IsOpen B:=U.isOpen.isOpenMap_subtype_val V ho
 have bs:B⊆j.source:=by rintro _ ⟨v,_,rfl⟩;exact (sub v v.property).1
 have o:IsOpen (j '' B):=j.isOpen_image_of_subset_source ob bs
 obtain ⟨_,⟨v,⟨u,hu,rfl⟩,rfl⟩,hr⟩:=(SourceCapPuncturedDensity.capCoverInclusion_dense x d n).inter_open_nonempty (j '' B) o ((ne.image _).image _)
 exact ⟨u,hu,(actual966_nondivisor_iff x d n S hn q u (sub u u.property).2).mpr hr⟩

theorem actual966_all_charts_regular_dense (hn:0<n)(q:actual962FullPiece x d n):
 let C:=actual966ChartAt x d n S hn q
 Dense {v:C.domain | C.projection v.val∉actualTwoCapDivisor x d S.completion}:=by
 rcases q with ⟨e|a,hm⟩
 · exact actual966_dense_on_domain x d n S hn ⟨.inl e,hm⟩
     ⟨_,actual966_domain_open x d n hn e hm⟩ (fun _ hv=>⟨hv.1,hv.2.1⟩)
 · exact actual966_dense_on_domain x d n S hn ⟨.inr a,hm⟩
     ⟨_,actual962_native_domain_open x d n hn ⟨.inr a,hm⟩ rfl⟩ (fun _ hv=>
       ⟨hv.1,((actual962_window_data x d n hn ⟨.inr a,hm⟩ rfl).2.2.1 hv.2).2⟩)

#print axioms actual966_all_charts_regular_dense
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.OutgoingFields809
