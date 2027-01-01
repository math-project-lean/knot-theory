import Outgoing1002Overlap
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.Reentry1002
open GG02 GG02.Outgoing809 GG02.Repair809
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
theorem actual950_outgoing_overlap_projection (hn:0<n) (q r:actual962FullPiece x d n) (k:Fin n)
 (u:E4) (hu:u∈(actual950OutgoingOverlap x d n hn q r k).source)
 (hup:actual962Chart x d n hn q u∈actual962FullPiece x d n) :
 actual962SameX x d n S hn r (actual950OutgoingOverlap x d n hn q r k u)=actual962SameX x d n S hn q u :=by
 let j:=actual962Chart x d n hn q
 let l:=actual962Chart x d n hn r
 let P:=actual950OutgoingOverlap x d n hn q r k
 have eq:capBranchedProjection x d n (l (P u))=capBranchedProjection x d n (j u):=
  (originalFullCapProjection_fiber_iff_orbit x d n hn _ _).mpr
   ⟨k,actual950_outgoing_overlap_readback x d n hn q r k u hu⟩
 have hvp:l (P u)∈actual962FullPiece x d n:=by
  change (capBranchedProjection x d n (l (P u))).val∈(capAttachmentBall x d:Set E4)
  rw [eq]
  exact hup
 change Geometry.GP942.Rescue809.outgoingInclusion x d S.completion _=Geometry.GP942.Rescue809.outgoingInclusion x d S.completion _
 apply congrArg _
 apply Subtype.ext
 rw [actual962_piece_point_val x d n r hvp,actual962_piece_point_val x d n q hup,eq]

theorem actual950_family_projection (hn:0<n) (q:actual962FullPiece x d n) (v:E4):
 (actual966ChartAt x d n S hn q).projection v=actual962SameX x d n S hn q v :=by
 rcases q with ⟨e|a,hm⟩ <;> rfl

theorem actual950_family_domain (hn:0<n) (q:actual962FullPiece x d n) (v:E4)
 (hv:v∈(actual966ChartAt x d n S hn q).domain):
 v∈(actual962Chart x d n hn q).source ∧
 actual962Chart x d n hn q v∈actual962FullPiece x d n :=by
 rcases q with ⟨e|a,hm⟩
 · exact ⟨hv.1,hv.2.1⟩
 · exact ⟨hv.1,((actual962_window_data x d n hn ⟨Sum.inr a,hm⟩ rfl).2.2.1 hv.2).2⟩

/-- Every equal-projection pair in the *registered* 966 family has an actual open,
projection-preserving, two-sided smooth local change. Orientation is a separate actual gauge step. -/
theorem actual950_registered_outgoing_local_lift (hn:0<n) (q r:actual962FullPiece x d n)
 (u v:E4) (hu:u∈(actual966ChartAt x d n S hn q).domain)
 (hv:v∈(actual966ChartAt x d n S hn r).domain)
 (same:(actual966ChartAt x d n S hn q).projection u=(actual966ChartAt x d n S hn r).projection v):
 ∃ k:Fin n,∃U:Set E4,
 IsOpen U ∧ u∈U ∧ U⊆(actual966ChartAt x d n S hn q).domain ∧
 U⊆(actual950OutgoingOverlap x d n hn q r k).source ∧
 MapsTo (actual950OutgoingOverlap x d n hn q r k) U (actual966ChartAt x d n S hn r).domain ∧
 actual950OutgoingOverlap x d n hn q r k u=v ∧
 ∀z∈U,(actual966ChartAt x d n S hn r).projection (actual950OutgoingOverlap x d n hn q r k z)=
  (actual966ChartAt x d n S hn q).projection z :=by
 have hq:=actual950_family_domain x d n S hn q u hu
 have hr:=actual950_family_domain x d n S hn r v hv
 rw [actual950_family_projection,actual950_family_projection] at same
 obtain ⟨k,mem,value⟩:=actual950_outgoing_pair_local_lift x d n S hn q r u v hq.1 hr.1 hq.2 hr.2 same
 let P:=actual950OutgoingOverlap x d n hn q r k
 let U:=(actual966ChartAt x d n S hn q).domain ∩
  (P.source ∩ P ⁻¹' (actual966ChartAt x d n S hn r).domain)
 have op:IsOpen U:=(actual966ChartAt x d n S hn q).domain_open.inter
  (P.continuousOn.isOpen_inter_preimage P.open_source (actual966ChartAt x d n S hn r).domain_open)
 refine ⟨k,U,op,⟨hu,mem,?_⟩,fun _ h=>h.1,fun _ h=>h.2.1,fun _ h=>h.2.2,value,?_⟩
 · change P u∈(actual966ChartAt x d n S hn r).domain
   rw [value];exact hv
 · intro z hz
   rw [actual950_family_projection,actual950_family_projection]
   exact actual950_outgoing_overlap_projection x d n S hn q r k z hz.2.1
    (actual950_family_domain x d n S hn q z hz.1).2
#print axioms actual950_outgoing_overlap_projection
#print axioms actual950_registered_outgoing_local_lift
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.Reentry1002
