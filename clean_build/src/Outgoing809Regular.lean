import Outgoing809Projection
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

/-- A genuine sheet supplied by the original positive cyclic covering, not an assumed inverse. -/
def actual966Sheet (e:CapCyclicComplementCover x d n):Set (CapFilledCarrier x d n):=
 capCoverInclusion x d n '' (((capCyclicCoverProjection_isCovering x d n).isLocalHomeomorph.localInverseAt e).target)

theorem actual966_sheet_data (e:CapCyclicComplementCover x d n):
 IsOpen (actual966Sheet x d n e) ∧ capCoverInclusion x d n e∈actual966Sheet x d n e ∧
 InjOn (capBranchedProjection x d n) (actual966Sheet x d n e):=by
 let h:=(capCyclicCoverProjection_isCovering x d n).isLocalHomeomorph
 refine ⟨(capCoverInclusion_isOpenEmbedding x d n).isOpenMap _ (h.localInverseAt e).open_target,
      ⟨e,h.self_mem_localInverseAt_target,rfl⟩,?_⟩
 rintro _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩ he
 have eq:capCyclicCoverProjection x d n a=capCyclicCoverProjection x d n b:=Subtype.ext he
 exact congrArg _ (h.injOn_localInverseAt_target ha hb eq)

def actual966Domain (hn:0<n) (e:CapCyclicComplementCover x d n)
 (hm:capCoverInclusion x d n e∈actual962FullPiece x d n):Set E4:=
 let q:actual962FullPiece x d n:=⟨_,hm⟩
 let j:=actual962Chart x d n hn q
 j.source ∩ j ⁻¹' ((actual962FullPiece x d n : Set _) ∩ actual966Sheet x d n e)

theorem actual966_domain_open (hn:0<n) (e:CapCyclicComplementCover x d n)
 (hm:capCoverInclusion x d n e∈actual962FullPiece x d n):IsOpen (actual966Domain x d n hn e hm):=by
 let j:=actual962Chart x d n hn ⟨_,hm⟩
 exact j.continuousOn.isOpen_inter_preimage j.open_source
   ((actual962FullPiece x d n).isOpen.inter (actual966_sheet_data x d n e).1)

theorem actual966_projection_data (hn:0<n) (e:CapCyclicComplementCover x d n)
 (hm:capCoverInclusion x d n e∈actual962FullPiece x d n):
 let q:actual962FullPiece x d n:=⟨_,hm⟩
 let U:=actual966Domain x d n hn e hm
 let π:=actual962SameX x d n S hn q
 ContinuousOn π U ∧ (∀A,IsOpen A→A⊆U→IsOpen (π '' A)) ∧ InjOn π U ∧
 ∃v∈U,π v=Geometry.GP942.Rescue809.outgoingInclusion x d S.completion ⟨(capBranchedProjection x d n q.val).val,hm⟩:=by
 intro q U π
 let j:=actual962Chart x d n hn q
 have prop (v:E4) (hv:v∈U):j v∈actual962FullPiece x d n:=hv.2.1
 have point (v:E4) (hv:v∈U): (actual962PiecePoint x d n q (j v)).val=(capBranchedProjection x d n (j v)).val:=
   actual962_piece_point_val x d n q (prop v hv)
 refine ⟨?_,?_,?_,?_⟩
 · have h:ContinuousOn (actual962PiecePoint x d n q ∘ j) U:=
     (actual962_piece_point_continuous x d n q).comp (j.continuousOn.mono (fun _ hv=>hv.1)) (fun _ hv=>hv.2.1)
   exact (Geometry.GP942.Rescue809.outgoingInclusion_open x d S.completion).continuous.comp_continuousOn h
 · intro A ho hs
   have hi:IsOpen (j '' A):=j.isOpen_image_of_subset_source ho (fun _ hv=>(hs hv).1)
   have sub:j '' A⊆actual962FullPiece x d n:=by rintro _ ⟨v,hv,rfl⟩;exact prop v (hs hv)
   have he:=(Geometry.GP942.Rescue809.outgoingInclusion_open x d S.completion).isOpenMap _
      (actual962_piece_point_open x d n hn q _ hi sub)
   change @IsOpen _ (Geometry.GP942.Rescue809.quotientTopology x d S.completion)
      ((fun v=>Geometry.GP942.Rescue809.outgoingInclusion x d S.completion (actual962PiecePoint x d n q (j v))) '' A)
   simpa only [Set.image_image] using he
 · intro a ha b hb he
   apply j.injOn ha.1 hb.1
   apply (actual966_sheet_data x d n e).2.2 ha.2.2 hb.2.2
   apply Subtype.ext
   have hh:actual962PiecePoint x d n q (j a)=actual962PiecePoint x d n q (j b):=
     (Geometry.GP942.Rescue809.outgoingInclusion_open x d S.completion).injective he
   rw [←point a ha,←point b hb,hh]
 · have ht:q.val∈j.target:=actual962_center_target x d n hn q
   have he:j (j.symm q.val)=q.val:=j.right_inv ht
   have hv:j.symm q.val∈U:=by
     refine ⟨j.map_target ht,?_⟩
     change j (j.symm q.val)∈(actual962FullPiece x d n:Set _) ∩ actual966Sheet x d n e
     rw [he];exact ⟨hm,(actual966_sheet_data x d n e).2.1⟩
   refine ⟨_,hv,?_⟩
   change Geometry.GP942.Rescue809.outgoingInclusion x d S.completion (actual962PiecePoint x d n q (j (j.symm q.val)))=_
   rw [he];congr 1;exact Subtype.ext (actual962_piece_point_val x d n q hm)
#print axioms actual966_projection_data
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.Outgoing809
