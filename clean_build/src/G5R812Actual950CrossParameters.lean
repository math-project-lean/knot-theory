import Compact809ActualXV2
import G5R812Outgoing884D3Consumer
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.G5R812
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
/-- Exact original gluing locator. Its time is in (0,width), not automatically below beta. -/
theorem actual950_outgoing_cross_parameter (c:capAttachmentBall x d)
 (a:capAttachmentOriginalPiece x d G)
 (same:Geometry.GP942.Rescue809.outgoingInclusion x d G c=rightInclusion (actualTwoCapOverlap x d G) a):
 ∃b:UnitS3 × capAttachmentTimeOpen x d,
 c=capAttachmentCapPoint x d b ∧ a=capAttachmentOriginalPoint x d G b ∧
 0<b.2.val ∧ b.2.val<capAttachmentWidth x d :=by
 have h:Sum.inl c∈(actualTwoCapOverlap x d G).source ∧ actualTwoCapOverlap x d G (Sum.inl c)=a:=
  (left_right_eq_iff (actualTwoCapOverlap x d G) _ _).mp same
 rw [actualTwoCapOverlap_source] at h
 obtain ⟨b,hb⟩:=h.1
 cases b with
 | inl b=>
  have cp:capAttachmentCapPoint x d b=c:=Sum.inl.inj hb
  have hon:=actualTwoCapOverlap_on x d G (Sum.inl b)
  change actualTwoCapOverlap x d G (Sum.inl (capAttachmentCapPoint x d b))=capAttachmentOriginalPoint x d G b at hon
  rw [cp] at hon
  exact ⟨b,cp.symm,(hon.symm.trans h.2).symm,b.2.property⟩
 | inr b=>cases hb

theorem actual950_incoming_cross_parameter (c:incomingCapBall)
 (a:capAttachmentOriginalPiece x d G)
 (same:Geometry.GP942.Rescue809.incomingInclusion x d G c=rightInclusion (actualTwoCapOverlap x d G) a):
 ∃b:UnitS3 × capAttachmentTimeOpen x d,
 c=incomingAttachmentCapPoint x d b ∧ a=incomingAttachmentOriginalPoint x d G b ∧
 0<b.2.val ∧ b.2.val<capAttachmentWidth x d :=by
 have h:Sum.inr c∈(actualTwoCapOverlap x d G).source ∧ actualTwoCapOverlap x d G (Sum.inr c)=a:=
  (left_right_eq_iff (actualTwoCapOverlap x d G) _ _).mp same
 rw [actualTwoCapOverlap_source] at h
 obtain ⟨b,hb⟩:=h.1
 cases b with
 | inl b=>cases hb
 | inr b=>
  have cp:incomingAttachmentCapPoint x d b=c:=Sum.inr.inj hb
  have hon:=actualTwoCapOverlap_on x d G (Sum.inr b)
  change actualTwoCapOverlap x d G (Sum.inr (incomingAttachmentCapPoint x d b))=incomingAttachmentOriginalPoint x d G b at hon
  rw [cp] at hon
  exact ⟨b,cp.symm,(hon.symm.trans h.2).symm,b.2.property⟩

theorem actual950_outgoing_ne_incoming (c:capAttachmentBall x d) (a:incomingCapBall):
 Geometry.GP942.Rescue809.outgoingInclusion x d G c≠Geometry.GP942.Rescue809.incomingInclusion x d G a :=by
 intro h
 have bad:Sum.inl c=Sum.inr a:=(leftInclusion_injective (actualTwoCapOverlap x d G)) h
 cases bad
#print axioms actual950_outgoing_cross_parameter
#print axioms actual950_incoming_cross_parameter
#print axioms actual950_outgoing_ne_incoming
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.G5R812
