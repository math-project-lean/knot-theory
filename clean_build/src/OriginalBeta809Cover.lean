import Compact809ActualXV2
import Full809FiniteIndex
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.OriginalBeta809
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
/-- Original attached-end locator needs only time > 2, not the old compact midpoint. -/
theorem actual950_above_two_in_collar (r:capAttachmentOriginalPiece x d G)
 (hr:2<actualAttachedTime d.disk r.val):
 ∃(side:Bool)(p:UnitS3 × capAttachmentTimeOpen x d),
  Geometry.GP01.actualOriginalSidePoint x d G side p=r :=by
 have rpos:0<actualAttachedTime d.disk r.val:=by linarith
 obtain ⟨side,p,hp⟩:=exists_actualOpenEnd_of_attachedTime_pos d.disk r.val rpos
 have ht:actualAttachedTime d.disk r.val=p.2.val:=by
  rw [←hp,actualAttachedTime_openEnd_all]
 have cut:actualAttachedTime d.disk r.val<(1+capAttachmentWidth x d)+1:=r.property
 let t:capAttachmentTimeOpen x d:=⟨p.2.val-2,by
  change 0<p.2.val-2 ∧ p.2.val-2<capAttachmentWidth x d
  constructor <;> linarith⟩
 refine ⟨side,(p.1,t),Subtype.ext ?_⟩
 rw [Geometry.GP01.actualOriginalSidePoint_value]
 have eq:Geometry.GP01.actualShiftedAttachmentParameter x d (p.1,t)=p:=by
  apply Prod.ext
  · rfl
  · apply Subtype.ext
    change 2+(p.2.val-2)=p.2.val
    ring
 change ASDGeometry.openEndMap side (Geometry.GP01.actualShiftedAttachmentParameter x d (p.1,t))=_
 rw [eq]
 exact hp

/-- Shrinking only the retained clock bound loses no point of the same X: the
removed original points are already in the two original cap inclusions. -/
theorem actual950_beta_safe_cover (β:ℝ) (hβ:0<β) (z:ActualTwoCapAttachment x d G):
 (∃r:capAttachmentOriginalPiece x d G,r.val∈SourceTruncatedCollarGluing.cutOpen G (1+β) ∧
   rightInclusion (actualTwoCapOverlap x d G) r=z) ∨
 (∃c:capAttachmentBall x d,Geometry.GP942.Rescue809.outgoingInclusion x d G c=z) ∨
 (∃c:incomingCapBall,Geometry.GP942.Rescue809.incomingInclusion x d G c=z) :=by
 obtain ⟨p,rfl⟩:=collarQuotient_surjective (actualTwoCapOverlap x d G) z
 rcases p with (c|c)|r
 · exact Or.inr (Or.inl ⟨c,rfl⟩)
 · exact Or.inr (Or.inr ⟨c,rfl⟩)
 · by_cases inside:r.val∈SourceTruncatedCollarGluing.cutOpen G (1+β)
   · exact Or.inl ⟨r,inside,rfl⟩
   · have bound:2+β≤actualAttachedTime d.disk r.val:=by
      have hh:¬actualAttachedTime d.disk r.val<(1+β)+1:=inside
      linarith
     obtain ⟨side,p,hp⟩:=actual950_above_two_in_collar x d G r (by linarith)
     cases side
     · apply Or.inr;apply Or.inr
       refine ⟨incomingAttachmentCapPoint x d p,?_⟩
       have eq:incomingAttachmentOriginalPoint x d G p=r:=hp
       change Geometry.GP942.Rescue809.incomingInclusion x d G (incomingAttachmentCapPoint x d p)=rightInclusion (actualTwoCapOverlap x d G) r
       rw [←eq]
       exact actualTwoCapAttachment_incoming_identification x d G p
     · apply Or.inr;apply Or.inl
       refine ⟨capAttachmentCapPoint x d p,?_⟩
       have eq:capAttachmentOriginalPoint x d G p=r:=hp
       change Geometry.GP942.Rescue809.outgoingInclusion x d G (capAttachmentCapPoint x d p)=rightInclusion (actualTwoCapOverlap x d G) r
       rw [←eq]
       exact actualTwoCapAttachment_outgoing_identification x d G p
#print axioms actual950_above_two_in_collar
#print axioms actual950_beta_safe_cover
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.OriginalBeta809
