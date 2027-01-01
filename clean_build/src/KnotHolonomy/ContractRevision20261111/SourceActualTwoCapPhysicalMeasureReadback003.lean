import KnotHolonomy.ContractRevision20261111.SourceActualTwoCapMeasureTransport001
import KnotHolonomy.ContractRevision20261111.SourceActualTwoCapFullMeasureOverlap001
import KnotHolonomy.ContractRevision20261110.SourceActualOutgoingRefinedPhysicalImage002
import KnotHolonomy.ContractRevision20261110.SourceActualIncomingOriginalMeasure001

/-!
Literal physical images and original-measure readback on the SAME two-cap X.
The incoming full-space equality retains the actual collar parameter and
divisor.  The retained measure is the original S.measure on the exact
physical complement preimage.  These are inputs to the actual seam caller;
no generic measure compatibility is added to the SOURCE Input.
-/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 2048
open Set Function Filter Topology MeasureTheory
open scoped Topology ENNReal

namespace KnotHolonomy.ContractRevision20261111.SourceActualTwoCapPhysicalMeasureReadback003
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts SourceOpenCollarGluing
open KnotHolonomy.ContractRevision20261110
open SourceActualCapAttachment SourceActualIncomingUnknotCollar001 SourceActualIncomingAttachment001
open SourceActualTwoCapGluing001 SourceActualTwoCapShrunkCover
open SourceActualTwoCapMeasurePartition SourceActualOutgoingRefinedPhysicalImage002
open SourceActualIncomingOriginalMeasure001
open SourceActualTwoCapMeasureTransport001 SourceActualTwoCapFullMeasureOverlap001
open SourceActualOriginalNormalFiniteMeasure001

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)
  (G : Completion.Geometry d.disk)

def incomingRefinedOriginalImage (gamma : ℝ)
    (A : Set (ActualTwoCapAttachment x d G)) : Set (Completion.Ambient d.disk) :=
  {z | ∃ a : UnitS3 × capAttachmentTimeOpen x d,
    a.2.val < gamma ∧
      leftInclusion (actualTwoCapOverlap x d G) (.inr (incomingAttachmentCapPoint x d a)) ∈ A ∧
      (incomingAttachmentOriginalPoint x d G a).val = z}

theorem retainedIncomingPhysicalImage_eq (gamma : ℝ)
    (A : Set (ActualTwoCapAttachment x d G)) :
    (fun q : retainedOriginalOpen x d G gamma => q.val.val) ''
      ((retainedOriginalInclusion x d G gamma) ⁻¹'
        (A ∩ range (leftInclusion (actualTwoCapOverlap x d G) ∘ Sum.inr))) =
      incomingRefinedOriginalImage x d G gamma A := by
  ext z
  constructor
  · rintro ⟨q, ⟨hA, p, hp⟩, rfl⟩
    change leftInclusion (actualTwoCapOverlap x d G) (.inr p) =
      retainedOriginalInclusion x d G gamma q at hp
    obtain ⟨a, ha, hcap, horiginal⟩ :=
      twoCap_incoming_refined_overlap x d G gamma p q hp
    refine ⟨a, ha, ?_, ?_⟩
    · rw [hcap, hp]
      exact hA
    · exact congrArg Subtype.val horiginal
  · rintro ⟨a, ha, hA, hz⟩
    let q : retainedOriginalOpen x d G gamma :=
      ⟨incomingAttachmentOriginalPoint x d G a,
        (incoming_parameter_mem_retained_iff x d G gamma a).mpr ha⟩
    have he : leftInclusion (actualTwoCapOverlap x d G)
        (.inr (incomingAttachmentCapPoint x d a)) =
          retainedOriginalInclusion x d G gamma q := by
      apply (left_right_eq_iff (actualTwoCapOverlap x d G)
        (.inr (incomingAttachmentCapPoint x d a)) q.val).mpr
      constructor
      · rw [actualTwoCapOverlap_source]
        exact ⟨.inr a, rfl⟩
      · exact actualTwoCapOverlap_on x d G (.inr a)
    refine ⟨q, ⟨?_, ?_⟩, ?_⟩
    · exact he ▸ hA
    · exact ⟨incomingAttachmentCapPoint x d a, he⟩
    · exact hz

universe u
variable {n : ℕ} {omega : ℝ} (S : ASDSetup.Raw.{u} d.disk n omega)

local instance : MeasurableSpace (Completion.Ambient d.disk) := borel _
local instance : BorelSpace (Completion.Ambient d.disk) := ⟨rfl⟩
local instance (gamma : ℝ) : MeasurableSpace (retainedOriginalOpen x d S.completion gamma) :=
  borel _
local instance (gamma : ℝ) : BorelSpace (retainedOriginalOpen x d S.completion gamma) := ⟨rfl⟩

theorem retainedOriginalAmbientImage_measurable (gamma : ℝ)
    (A : Set (ActualTwoCapAttachment x d S.completion)) (hA : MeasurableSet A) :
    MeasurableSet (retainedOriginalAmbientPoint x d S.completion gamma ''
      (retainedOriginalInclusion x d S.completion gamma ⁻¹' A)) := by
  apply (retainedOriginalAmbientPoint_isOpenEmbedding x d S.completion gamma).measurableEmbedding.measurableSet_image.mpr
  exact (retainedOriginalInclusion_isOpenEmbedding x d S.completion gamma).continuous.measurable hA

theorem actualRetainedOriginalMeasureOnX_originalS (gamma : ℝ)
    (A : Set (ActualTwoCapAttachment x d S.completion)) (hA : MeasurableSet A) :
    actualRetainedOriginalMeasureOnX x d S gamma A =
      S.measure ((Subtype.val : ASDGeometry.Complement S.completion →
        Completion.Ambient d.disk) ⁻¹'
        (retainedOriginalAmbientPoint x d S.completion gamma ''
          (retainedOriginalInclusion x d S.completion gamma ⁻¹' A))) := by
  rw [actualRetainedOriginalMeasureOnX_apply]
  exact originalAmbientPhysicalMeasure_apply S _
    (retainedOriginalAmbientImage_measurable x d S gamma A hA)

theorem actualRetainedOriginalMeasureOnX_outgoing_image (gamma : ℝ)
    (A : Set (ActualTwoCapAttachment x d S.completion)) (hA : MeasurableSet A) :
    actualRetainedOriginalMeasureOnX x d S gamma
        (A ∩ actualMeasureOutgoing x d S.completion) =
      S.measure ((Subtype.val : ASDGeometry.Complement S.completion →
        Completion.Ambient d.disk) ⁻¹'
        outgoingRefinedOriginalImage x d S.completion gamma A) := by
  rw [actualRetainedOriginalMeasureOnX_originalS x d S gamma _
    (hA.inter (actualMeasureOutgoing_open x d S.completion).measurableSet)]
  congr 1
  exact congrArg (Set.preimage (Subtype.val : ASDGeometry.Complement S.completion →
    Completion.Ambient d.disk))
      (retainedOutgoingPhysicalImage_eq x d S.completion gamma A)

theorem actualRetainedOriginalMeasureOnX_incoming_image (gamma : ℝ)
    (A : Set (ActualTwoCapAttachment x d S.completion)) (hA : MeasurableSet A) :
    actualRetainedOriginalMeasureOnX x d S gamma
        (A ∩ actualMeasureIncoming x d S.completion) =
      S.measure ((Subtype.val : ASDGeometry.Complement S.completion →
        Completion.Ambient d.disk) ⁻¹'
        incomingRefinedOriginalImage x d S.completion gamma A) := by
  rw [actualRetainedOriginalMeasureOnX_originalS x d S gamma _
    (hA.inter (actualMeasureIncoming_open x d S.completion).measurableSet)]
  congr 1
  exact congrArg (Set.preimage (Subtype.val : ASDGeometry.Complement S.completion →
    Completion.Ambient d.disk))
      (retainedIncomingPhysicalImage_eq x d S.completion gamma A)

#print axioms retainedIncomingPhysicalImage_eq
#print axioms actualRetainedOriginalMeasureOnX_originalS
#print axioms actualRetainedOriginalMeasureOnX_outgoing_image
#print axioms actualRetainedOriginalMeasureOnX_incoming_image
end KnotHolonomy.ContractRevision20261111.SourceActualTwoCapPhysicalMeasureReadback003
