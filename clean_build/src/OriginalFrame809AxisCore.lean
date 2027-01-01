import OriginalFrame809FiniteOrbit
noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.OriginalWeight809
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.Outgoing809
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



/-- The chart centre over the actual branch surface is fixed by EVERY element
of this named coordinate action, so sign-positive OR sign-negative neighborhoods
can be protected without any raw orientation assumption away from the centre. -/
theorem actual972_original_axis_fixed_center (hn:0<n)(p:SourceActualCapNormalCharts.CapSurface x)
 (hm:(Sum.inr p:CapFilledCarrier x d n)∈actual962FullPiece x d n):
 let q:actual962FullPiece x d n:=⟨.inr p,hm⟩
 let j:=actual962Chart x d n hn q
 let C:=actual962ChartAtAxis x d n S hn p hm
 let v:=j.symm q.val
 v∈C.domain ∧ C.projection v=Geometry.GP942.Rescue809.outgoingInclusion x d S.completion
    ⟨(capBranchedProjection x d n q.val).val,hm⟩ ∧ ∀g,C.deck g v=v:=by
 intro q j C v
 have ht:q.val∈j.target:=actual962_center_target x d n hn q
 have hi:j v=q.val:=j.right_inv ht
 have hv:v∈C.domain:=by
   refine ⟨j.map_target ht,?_⟩;change j v∈actual962AxisWindow x d n hn q
   rw [hi];exact (actual962_window_data x d n hn q rfl).2.1
 refine ⟨hv,?_,?_⟩
 · change Geometry.GP942.Rescue809.outgoingInclusion x d S.completion (actual962PiecePoint x d n q (j v))=_
   rw [hi];congr 1;exact Subtype.ext (actual962_piece_point_val x d n q q.property)
 · intro g
   have h:=actual962_deck_readback x d n hn q rfl g v hv
   apply j.injOn h.2.1 hv.1
   rw [h.1,hi]
   exact Function.IsFixedPt.iterate (show Function.IsFixedPt (capFilledPositiveDeck x d n) q.val from rfl) g.val

theorem actual972_axis_base_open (hn:0<n)(p:SourceActualCapNormalCharts.CapSurface x)
 (hm:(Sum.inr p:CapFilledCarrier x d n)∈actual962FullPiece x d n) (W:Set E4) (oW:IsOpen W)
 (hw:(actual962Chart x d n hn ⟨.inr p,hm⟩).symm (Sum.inr p)∈W):
 let C:=actual962ChartAtAxis x d n S hn p hm
 ∃V:Set (ActualTwoCapAttachment x d S.completion),IsOpen V ∧
 Geometry.GP942.Rescue809.outgoingInclusion x d S.completion ⟨(capBranchedProjection x d n (.inr p)).val,hm⟩∈V ∧
 ∀z∈C.domain,C.projection z∈V→z∈W:=by
 intro C
 obtain ⟨hv,hp,fix⟩:=actual972_original_axis_fixed_center x d n S hn p hm
 obtain ⟨V,hV,center,all⟩:=native972_shrink_around_orbit C _ hv W oW (fun g=>by rw [fix g];exact hw)
 exact ⟨V,hV,hp ▸ center,all⟩
#print axioms actual972_axis_base_open
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.OriginalWeight809
