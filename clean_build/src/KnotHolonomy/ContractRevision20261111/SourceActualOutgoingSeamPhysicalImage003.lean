import KnotHolonomy.ContractRevision20261111.SourceActualTwoCapPhysicalMeasureReadback003
import KnotHolonomy.ContractRevision20261110.SourceActualCapGlobalOriginalMeasure

/-!
The outgoing physical seam is derived from the actual cap collar and its
actual branched projection.  In particular, the image in the original
complement is identified point by point; no generic compatibility of
measures is assumed here.  This file is a candidate until qualified.
-/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 2048
open Set Function Filter Topology MeasureTheory Manifold
open scoped Topology ENNReal Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261111.SourceActualOutgoingSeamPhysicalImage003
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.Geometry.SeifertRadialPushIn (ClosedBall4)
open KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts SourceOpenCollarGluing
open SourceActualSeifertCap SourceCapBranchedCarrier SourceCapBranchedTopology
open SourceActualCapEvenlyCovered SourceCapProjectionMatchingNeighborhood
open SourceCapFilledChartedSpace SourceCapFilledSmoothManifold
open SourceCapPuncturedSpherePhysical SourceCapCommonCollarExtension
open SourceActualCapInteriorCollar SourceActualCapOriginalCollar SourceActualCapPuncturedCollar
open SourceFiniteCoverQuotientMeasure SourceCornerChartMeasure SourceCapMatchedCollarMetric
open KnotHolonomy.ContractRevision20261110
open SourceActualCapAttachment SourceActualTwoCapGluing001 SourceActualTwoCapShrunkCover
open SourceActualTwoCapMatchedCover SourceActualTwoCapMeasurePartition
open SourceActualOutgoingRefinedPhysicalImage002 SourceActualCapOriginalMeasure
open SourceActualCapGlobalOriginalMeasure
open SourceActualTwoCapMeasureTransport001 SourceActualTwoCapPhysicalMeasureReadback003

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)
  (G : Completion.Geometry d.disk)

def outgoingSeamBallSet (gamma : ℝ)
    (A : Set (ActualTwoCapAttachment x d G)) : Set ClosedBall4 :=
  outgoingAttachmentClosedPoint x d ''
    ((leftInclusion (actualTwoCapOverlap x d G) ∘ Sum.inl) ⁻¹'
      (A ∩ range (retainedOriginalInclusion x d G gamma)))

theorem outgoingSeamBallSet_parameter (gamma : ℝ)
    (A : Set (ActualTwoCapAttachment x d G)) (y : ClosedBall4) :
    y ∈ outgoingSeamBallSet x d G gamma A ↔
      ∃ a : UnitS3 × capAttachmentTimeOpen x d,
        a.2.val < gamma ∧
        leftInclusion (actualTwoCapOverlap x d G) (.inl (capAttachmentCapPoint x d a)) ∈ A ∧
        outgoingAttachmentClosedPoint x d (capAttachmentCapPoint x d a) = y := by
  constructor
  · rintro ⟨p, ⟨hA, q, hq⟩, hpy⟩
    have he : leftInclusion (actualTwoCapOverlap x d G) (.inl p) =
        retainedOriginalInclusion x d G gamma q := hq.symm
    obtain ⟨a, ha, hp, _⟩ := twoCap_outgoing_refined_overlap x d G gamma p q he
    refine ⟨a, ha, ?_, ?_⟩
    · rw [hp]
      exact hA
    · rw [hp]
      exact hpy
  · rintro ⟨a, ha, hA, hay⟩
    let q : retainedOriginalOpen x d G gamma :=
      ⟨capAttachmentOriginalPoint x d G a,
        (outgoing_parameter_mem_retained_iff x d G gamma a).mpr ha⟩
    have he : leftInclusion (actualTwoCapOverlap x d G)
        (.inl (capAttachmentCapPoint x d a)) =
          retainedOriginalInclusion x d G gamma q := by
      apply (left_right_eq_iff (actualTwoCapOverlap x d G)
        (.inl (capAttachmentCapPoint x d a)) q.val).mpr
      constructor
      · rw [actualTwoCapOverlap_source]
        exact ⟨.inl a, rfl⟩
      · exact actualTwoCapOverlap_on x d G (.inl a)
    exact ⟨capAttachmentCapPoint x d a, ⟨hA, q, he.symm⟩, hay⟩

universe u
variable (n : ℕ) (hn : 0 < n) {omega : ℝ} (S : ASDSetup.Raw.{u} d.disk n omega)

local instance : MeasurableSpace (CapFilledCarrier x d n) := borel _
local instance : BorelSpace (CapFilledCarrier x d n) := ⟨rfl⟩
local instance : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
local instance : BorelSpace (ASDGeometry.Complement S.completion) := ⟨rfl⟩

theorem capAttachmentPhysical_val (k : Circle)
    (a : UnitS3 × capAttachmentTimeOpen x d)
    (ha : (capAttachmentCapPoint x d a).val ∉ sourceCapDivisor x d)
    (z : CapFilledCarrier x d n)
    (hz : capBranchedProjection x d n z =
      outgoingAttachmentClosedPoint x d (capAttachmentCapPoint x d a)) :
    (capExtendedSpherePhysical x d n hn S k z).val =
      (capAttachmentOriginalPoint x d S.completion a).val := by
  let y : capPuncturedCollarOpen x d :=
    ⟨(capAttachmentCapPoint x d a).val,
      (capInteriorCollarDiffeomorph x d (capAttachmentParameter x d a)).property, ha⟩
  have hzy : capBranchedProjection x d n z = capPuncturedCollarInclusion x d y := by
    exact hz.trans (Subtype.ext rfl)
  have hp := congrArg Subtype.val
    (capExtendedSpherePhysical_eq_original x d n hn S k z y hzy)
  have horiginal : (capPuncturedOriginalDiffeomorph x d S.completion y).val.val =
      (capAttachmentOriginalPoint x d S.completion a).val := by
    exact capOriginalCollar_at_parameter x d S.completion (capAttachmentParameter x d a)
  exact hp.trans horiginal

theorem outgoingSeam_physical_image (k : Circle) (gamma : ℝ)
    (A : Set (ActualTwoCapAttachment x d S.completion)) :
    capExtendedSpherePhysical x d n hn S k ''
      (capBranchedProjection x d n ⁻¹'
        (outgoingSeamBallSet x d S.completion gamma A ∩ capPuncturedBallOpen x d)) =
      (Subtype.val : ASDGeometry.Complement S.completion → Completion.Ambient d.disk) ⁻¹'
        outgoingRefinedOriginalImage x d S.completion gamma A := by
  ext q
  constructor
  · rintro ⟨z, ⟨hzB, hzoff⟩, rfl⟩
    obtain ⟨a, ha, hA, hay⟩ :=
      (outgoingSeamBallSet_parameter x d S.completion gamma A _).mp hzB
    have hoff : (capAttachmentCapPoint x d a).val ∉ sourceCapDivisor x d := by
      change (capBranchedProjection x d n z).val ∉ sourceCapDivisor x d at hzoff
      rw [← hay] at hzoff
      exact hzoff
    exact ⟨a, ha, hA, (capAttachmentPhysical_val x d n hn S k a hoff z hay.symm).symm⟩
  · rintro ⟨a, ha, hA, haq⟩
    have hoff : (capAttachmentCapPoint x d a).val ∉ sourceCapDivisor x d := by
      intro hc
      have hdiv := (actualCapAttachment_divisor_iff x d S.completion a).mp hc
      rw [haq] at hdiv
      exact q.property hdiv
    obtain ⟨z, hz⟩ := capBranchedProjection_surjective x d n
      (outgoingAttachmentClosedPoint x d (capAttachmentCapPoint x d a))
    refine ⟨z, ⟨?_, ?_⟩, ?_⟩
    · exact (outgoingSeamBallSet_parameter x d S.completion gamma A _).mpr
        ⟨a, ha, hA, hz.symm⟩
    · change (capBranchedProjection x d n z).val ∉ sourceCapDivisor x d
      rw [hz]
      exact hoff
    · apply Subtype.ext
      exact (capAttachmentPhysical_val x d n hn S k a hoff z hz).trans haq

#print axioms outgoingSeamBallSet_parameter
#print axioms capAttachmentPhysical_val
#print axioms outgoingSeam_physical_image
end KnotHolonomy.ContractRevision20261111.SourceActualOutgoingSeamPhysicalImage003
