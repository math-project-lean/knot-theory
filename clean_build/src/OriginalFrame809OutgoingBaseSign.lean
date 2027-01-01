import OriginalFrame809AxisCore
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



theorem actual973_fixed_orbit_physical_hit (hn:0<n)(q:actual962FullPiece x d n):
 let C:=actual966ChartAt x d n S hn q
 ∃v∈C.domain,C.projection v=Geometry.GP942.Rescue809.outgoingInclusion x d S.completion
 ⟨(capBranchedProjection x d n q.val).val,q.property⟩ ∧ ∀g,C.deck g v=v:=by
 rcases q with ⟨e|a,hm⟩
 · obtain ⟨v,hv,hp⟩:=(actual966_projection_data x d n S hn e hm).2.2.2
   exact ⟨v,hv,hp,fun _=>rfl⟩
 · exact ⟨_,actual972_original_axis_fixed_center x d n S hn a hm⟩

theorem actual973_chart_source_subset (hn:0<n)(q:actual962FullPiece x d n):
 (actual966ChartAt x d n S hn q).domain⊆(actual962Chart x d n hn q).source:=by
 rcases q with ⟨e|a,hm⟩ <;> exact fun _ hv=>hv.1

/-- The original outgoing chart at its original same-X centre q supplies a
single coordinate sign on every lift of an actual base-open around that point.
No extra orientability or signed-deck invariance premise. -/
theorem actual973_outgoing_base_sign (hn:0<n)(q:actual962FullPiece x d n):
 let C:=actual966ChartAt x d n S hn q
 let w:=actual950OutgoingWeight x d n hn q
 ∃c∈C.domain,C.projection c=Geometry.GP942.Rescue809.outgoingInclusion x d S.completion
 ⟨(capBranchedProjection x d n q.val).val,q.property⟩ ∧
  ∃V:TopologicalSpace.Opens (ActualTwoCapAttachment x d S.completion),C.projection c∈V ∧
   ∀z∈C.domain,C.projection z∈V→0<axis953Sign (w c)*w z:=by
 intro C w
 obtain ⟨c,hc,eq,fix⟩:=actual973_fixed_orbit_physical_hit x d n S hn q
 have dc:=(actual973_chart_source_subset x d n S hn q) hc
 have wd:=actual950_outgoing_weight_data x d n hn q
 let W:Set E4:=(actual962Chart x d n hn q).source ∩ (fun z=>axis953Sign (w c)*w z) ⁻¹' Set.Ioi 0
 have cont:ContinuousOn (fun z=>axis953Sign (w c)*w z) (actual962Chart x d n hn q).source:=
   continuousOn_const.mul wd.1
 have oW:IsOpen W:=cont.isOpen_inter_preimage (actual962Chart x d n hn q).open_source isOpen_Ioi
 have inW:c∈W:=⟨dc,axis953_sign_at_center (wd.2 c dc)⟩
 obtain ⟨V,oV,pc,safe⟩:=native972_shrink_around_orbit C c hc W oW (fun g=>by rw [fix g];exact inW)
 exact ⟨c,hc,eq,⟨V,oV⟩,pc,fun z hz h=>(safe z hz h).2⟩
#print axioms actual973_outgoing_base_sign
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.OriginalWeight809
