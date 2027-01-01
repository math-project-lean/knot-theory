import OutgoingField809Density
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



open SourceActualBallSmoothAtlas SourceActualBallSmoothInclusion SourceCapFilledChartEmbedding
open SourceCapHalfspaceModel SourceInteriorEuclideanCharts SourceCapFilledChartedSpace

/-- Each point above Xreg admits a genuine existing smooth partial chart
(therefore a C-infinity inverse), with the literal coarse projection on its
open intersection with the original chart; the target here is actual Xreg. -/
theorem actual966_any_regular_to_Xreg (hn:0<n)(q:actual962FullPiece x d n)
 (U:TopologicalSpace.Opens E4)
 (sub:∀v∈U,v∈(actual962Chart x d n hn q).source ∧ actual962Chart x d n hn q v∈actual962FullPiece x d n)
 (v:E4)(hv:v∈U)(reg:actual962SameX x d n S hn q v∉actualTwoCapDivisor x d S.completion):
 letI:=S.completion.ambientCharts
 letI:=S.completion.ambientManifold
 ∃P:PartialDiffeomorph (𝓡 4) (𝓡 4) E4 (ActualTwoCapComplement x d S.completion) ∞,
  v∈P.source ∧ ∀t∈P.source,t∈U→(P t).val=actual962SameX x d n S hn q t:=by
 letI:=S.completion.ambientCharts
 letI:=S.completion.ambientManifold
 let j:=actual962Chart x d n hn q
 let b:=actual962PiecePoint x d n q (j v)
 have rr:b.val∉sourceCapDivisor x d:=(not_congr (actualTwoCapDivisor_outgoing_readback x d S.completion b)).mp reg
 let k:outgoingComplementOpen x d:=⟨b,rr⟩
 have point:(capBranchedProjection x d n (j v)).val=k.val.val:=
  (actual962_piece_point_val x d n q (sub v hv).2).symm
 obtain ⟨P,pv,read⟩:=repair809_regular_coordinate_Xreg x d n S hn
  (actual962Interior x d n hn q) v (sub v hv).1
  ((actual966_nondivisor_iff x d n S hn q v (sub v hv).2).mp reg) k point
 refine ⟨P,pv,?_⟩
 intro t ht ut
 obtain ⟨c,hc,hv'⟩:=read t ht
 have he:c.val=actual962PiecePoint x d n q (j t):=Subtype.ext
   (hv'.trans (actual962_piece_point_val x d n q (sub t ut).2).symm)
 rw [hc]
 change Geometry.GP942.Rescue809.outgoingInclusion x d S.completion c.val=
  Geometry.GP942.Rescue809.outgoingInclusion x d S.completion (actual962PiecePoint x d n q (j t))
 exact congrArg (Geometry.GP942.Rescue809.outgoingInclusion x d S.completion) he

theorem actual966_all_registered_regular_Xreg (hn:0<n)(q:actual962FullPiece x d n) (v:E4)
 (hv:v∈(actual966ChartAt x d n S hn q).domain)
 (reg:(actual966ChartAt x d n S hn q).projection v∉actualTwoCapDivisor x d S.completion):
 letI:=S.completion.ambientCharts
 letI:=S.completion.ambientManifold
 ∃P:PartialDiffeomorph (𝓡 4) (𝓡 4) E4 (ActualTwoCapComplement x d S.completion) ∞,
  v∈P.source ∧ ∀t∈P.source,t∈(actual966ChartAt x d n S hn q).domain→(P t).val=(actual966ChartAt x d n S hn q).projection t:=by
 rcases q with ⟨e|a,hm⟩
 · exact actual966_any_regular_to_Xreg x d n S hn ⟨.inl e,hm⟩
     ⟨_,actual966_domain_open x d n hn e hm⟩ (fun _ h=>⟨h.1,h.2.1⟩) v hv reg
 · exact actual966_any_regular_to_Xreg x d n S hn ⟨.inr a,hm⟩
     ⟨_,actual962_native_domain_open x d n hn ⟨.inr a,hm⟩ rfl⟩ (fun _ h=>
       ⟨h.1,((actual962_window_data x d n hn ⟨.inr a,hm⟩ rfl).2.2.1 h.2).2⟩) v hv reg
#print axioms actual966_all_registered_regular_Xreg
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.OutgoingFields809
