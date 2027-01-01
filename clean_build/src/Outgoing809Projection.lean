import Outgoing809Interior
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
def actual962PiecePoint (q:actual962FullPiece x d n) (v:CapFilledCarrier x d n):capAttachmentBall x d :=
 if h:(capBranchedProjection x d n v).val ∈ capAttachmentBall x d then ⟨_,h⟩ else ⟨_,q.property⟩

theorem actual962_piece_point_val (q:actual962FullPiece x d n) {v:CapFilledCarrier x d n} (hv:v∈actual962FullPiece x d n):
 (actual962PiecePoint x d n q v).val=(capBranchedProjection x d n v).val:=by
 have h:(capBranchedProjection x d n v).val∈capAttachmentBall x d:=hv
 simp [actual962PiecePoint,h]

theorem actual962_piece_point_open (hn:0<n) (q:actual962FullPiece x d n)
 (U:Set (CapFilledCarrier x d n)) (ho:IsOpen U) (hs:U⊆actual962FullPiece x d n):
 IsOpen (actual962PiecePoint x d n q '' U):=by
 let C:capAttachmentBall x d→ClosedBall4:=fun z=>⟨z.val,Metric.ball_subset_closedBall z.property⟩
 have hC:Continuous C:=continuous_subtype_val.subtype_mk _
 have eq:actual962PiecePoint x d n q '' U=C ⁻¹' (capBranchedProjection x d n '' U):=by
   ext z
   constructor
   · rintro ⟨v,hv,rfl⟩
     exact ⟨v,hv,Subtype.ext (actual962_piece_point_val x d n q (hs hv)).symm⟩
   · rintro ⟨v,hv,e⟩
     exact ⟨v,hv,Subtype.ext ((actual962_piece_point_val x d n q (hs hv)).trans (congrArg Subtype.val e))⟩
 rw [eq]
 exact ((actual962_original_open x d n hn) _ ho).preimage hC

theorem actual962_piece_point_continuous (q:actual962FullPiece x d n):
 ContinuousOn (actual962PiecePoint x d n q) (actual962FullPiece x d n):=by
 rw [continuousOn_iff_continuous_domRestrict]
 let f:actual962FullPiece x d n → capAttachmentBall x d :=fun z=>⟨(capBranchedProjection x d n z.val).val,z.property⟩
 have hf:Continuous f:=(continuous_subtype_val.comp ((capBranchedProjection_continuous x d n).comp continuous_subtype_val)).subtype_mk _
 apply hf.congr
 intro v
 exact Subtype.ext (actual962_piece_point_val x d n q v.property).symm

def actual962NativeDomain (hn:0<n) (q:actual962FullPiece x d n):Set E4:=
 let j:=actual962Chart x d n hn q
 j.source ∩ j ⁻¹' (actual962AxisWindow x d n hn q)

def actual962SameX (hn:0<n) (q:actual962FullPiece x d n) (v:E4):ActualTwoCapAttachment x d S.completion:=
 Geometry.GP942.Rescue809.outgoingInclusion x d S.completion (actual962PiecePoint x d n q ((actual962Chart x d n hn q) v))

theorem actual962_native_domain_open (hn:0<n) (q:actual962FullPiece x d n)
 (fixed:capFilledPositiveDeck x d n q.val=q.val): IsOpen (actual962NativeDomain x d n hn q):=by
 let j:=actual962Chart x d n hn q
 exact j.continuousOn.isOpen_inter_preimage j.open_source (actual962_window_data x d n hn q fixed).1

theorem actual962_sameX_continuous (hn:0<n) (q:actual962FullPiece x d n)
 (fixed:capFilledPositiveDeck x d n q.val=q.val):
 ContinuousOn (actual962SameX x d n S hn q) (actual962NativeDomain x d n hn q):=by
 let j:=actual962Chart x d n hn q
 have h:ContinuousOn (actual962PiecePoint x d n q ∘ j) (actual962NativeDomain x d n hn q):=
   (actual962_piece_point_continuous x d n q).comp (j.continuousOn.mono (fun _ hv=>hv.1))
     (fun _ hv=>((actual962_window_data x d n hn q fixed).2.2.1 hv.2).2)
 exact (Geometry.GP942.Rescue809.outgoingInclusion_open x d S.completion).continuous.comp_continuousOn h

theorem actual962_sameX_open (hn:0<n) (q:actual962FullPiece x d n)
 (fixed:capFilledPositiveDeck x d n q.val=q.val)
 (U:Set E4) (ho:IsOpen U) (hs:U⊆actual962NativeDomain x d n hn q):
 IsOpen (actual962SameX x d n S hn q '' U):=by
 let j:=actual962Chart x d n hn q
 have hi:IsOpen (j '' U):=j.isOpen_image_of_subset_source ho (fun u hu=>(hs hu).1)
 have hx:j '' U⊆actual962FullPiece x d n:=by
   rintro _ ⟨v,hv,rfl⟩;exact ((actual962_window_data x d n hn q fixed).2.2.1 (hs hv).2).2
 have he:= (Geometry.GP942.Rescue809.outgoingInclusion_open x d S.completion).isOpenMap _
   (actual962_piece_point_open x d n hn q _ hi hx)
 change @IsOpen _ (Geometry.GP942.Rescue809.quotientTopology x d S.completion) ((fun v=>Geometry.GP942.Rescue809.outgoingInclusion x d S.completion (actual962PiecePoint x d n q (j v))) '' U)
 simpa only [Set.image_image] using he
#print axioms actual962_sameX_open
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.Outgoing809
