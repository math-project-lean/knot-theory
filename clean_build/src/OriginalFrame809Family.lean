import OriginalFrame809OutgoingV2
import OriginalFrame809Ordinary
import OriginalFrame809RetainedV2
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Registry809
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Incoming809
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.Outgoing809
noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.NormalizedFamily809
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
open GG06.Rescue809 GG25Canonical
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



open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306
open SourceActualIncomingBallNative001



open GG02.OriginalBeta809 GG02.OriginalFrame809 GG02.OriginalWeight809

abbrev Normalized809Index :=
 actual962FullPiece x d n ⊕ incomingCapBall ⊕
 (Σp:Completion.Surface d.disk,retained949Domain x d n S p) ⊕
 (Σq:capAttachmentOriginalPiece x d S.completion,(retained949RegularChart x d n S q).domain)

def normalized809Family (hn:0<n) (β:ℝ):Normalized809Index x d n S→Native949ChartData (ActualTwoCapAttachment x d S.completion)
 | .inl q=>outgoing809NormalizedChart x d n S hn q
 | .inr (.inl q)=>incoming949Chart x d n S hn q
 | .inr (.inr (.inl q))=>retained809NormalizedChart x d n S hn β q.1 q.2
 | .inr (.inr (.inr q))=>retained809OrdinaryNormalizedChart x d n S β q.1 q.2

theorem normalized809_family_covers (hn:0<n) (β:ℝ) (hβ:0<β)
 (y:ActualTwoCapAttachment x d S.completion):
 ∃i:Normalized809Index x d n S,∃v∈(normalized809Family x d n S hn β i).domain,
 (normalized809Family x d n S hn β i).projection v=y:=by
 rcases actual950_beta_image_cover x d S.completion β hβ y with hV|ho|hi
 · obtain ⟨r,hr,rfl⟩:=hV
   have hbV:rightInclusion (actualTwoCapOverlap x d S.completion) r∈actual950RetainedBetaImage x d S.completion β:=⟨r,hr,rfl⟩
   rcases retained949_covered x d n hn S r with ⟨p,b,hb⟩|hreg
   · have he:(retained949Chart x d n hn S p b).projection b.val=rightInclusion (actualTwoCapOverlap x d S.completion) r:=
       (native949_extend_apply (retained949Map x d n S p) b b).trans hb
     have bm:(retained949Chart x d n hn S p b).projection b.val∈actual950RetainedBetaImage x d S.completion β:=he.symm ▸ hbV
     obtain ⟨hv,hp⟩:=retained809_normalized_center x d n S hn β p b bm
     exact ⟨.inr (.inr (.inl ⟨p,b⟩)),_,hv,hp.trans he⟩
   · let j:=retained949RegularCoordinate x d n S r
     have ht:rightInclusion (actualTwoCapOverlap x d S.completion) r∈j.target:=by rw [retained949_regular_range x d n S r];exact hreg
     let v:(retained949RegularChart x d n S r).domain:=⟨j.symm _,j.map_target ht⟩
     have he:(retained949RegularChart x d n S r).projection v.val=rightInclusion (actualTwoCapOverlap x d S.completion) r:=j.right_inv ht
     have bm:(retained949RegularChart x d n S r).projection v.val∈actual950RetainedBetaImage x d S.completion β:=he.symm ▸ hbV
     obtain ⟨hv,hp⟩:=retained809_ordinary_normalized_center x d n S β r v bm
     exact ⟨.inr (.inr (.inr ⟨r,v⟩)),_,hv,hp.trans he⟩
 · obtain ⟨q,rfl⟩:=ho
   obtain ⟨q,v,hv,hp⟩:=outgoing809_normalized_cover x d n S hn q
   exact ⟨.inl q,v,hv,hp⟩
 · obtain ⟨q,rfl⟩:=hi
   have hm:Geometry.GP942.Rescue809.incomingInclusion x d S.completion q∈
    (incoming949Chart x d n S hn q).projection '' (incoming949Chart x d n S hn q).domain := by
    rw [incoming949_chart_whole_piece x d n S hn q]
    exact ⟨q,rfl⟩
   obtain ⟨v,hv,he⟩:=hm
   exact ⟨.inr (.inl q),v,hv,he⟩
#print axioms normalized809_family_covers
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.NormalizedFamily809
