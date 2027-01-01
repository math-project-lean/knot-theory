import KnotHolonomy.ContractRevision20261111.SourceActualTwoCapPhysicalMeasureReadback003
import KnotHolonomy.ContractRevision20261110.SourceActualIncomingMeasureSheets001

/-!
Literal incoming seam set and physical-measure readback.  The image is
computed using the existing actualIncomingOverlap, its actual parameter
and divisor equivalence.  This candidate asserts no normalized cap-volume
matching until that separate actual metric-volume supplier is provided.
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

namespace KnotHolonomy.ContractRevision20261111.SourceActualIncomingSeamPhysicalImage003
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts SourceOpenCollarGluing
open KnotHolonomy.ContractRevision20261110
open SourceActualCapAttachment SourceActualIncomingUnknotCollar001 SourceActualIncomingAttachment001
open SourceActualTwoCapGluing001 SourceActualTwoCapShrunkCover SourceActualTwoCapComplement
open SourceActualIncomingOriginalMeasure001 SourceActualIncomingMetricWindows001 SourceActualIncomingMeasureSheets001
open SourceActualTwoCapMeasureTransport001 SourceActualTwoCapFullMeasureOverlap001
open SourceActualTwoCapPhysicalMeasureReadback003

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)
  (G : Completion.Geometry d.disk)

def incomingSeamBallSet (gamma : ℝ)
    (A : Set (ActualTwoCapAttachment x d G)) : Set incomingCapBall :=
  (leftInclusion (actualTwoCapOverlap x d G) ∘ Sum.inr) ⁻¹'
    (A ∩ range (retainedOriginalInclusion x d G gamma))

theorem incomingSeamBallSet_parameter (gamma : ℝ)
    (A : Set (ActualTwoCapAttachment x d G)) (p : incomingCapBall) :
    p ∈ incomingSeamBallSet x d G gamma A ↔
      ∃ a : UnitS3 × capAttachmentTimeOpen x d,
        a.2.val < gamma ∧
        leftInclusion (actualTwoCapOverlap x d G) (.inr (incomingAttachmentCapPoint x d a)) ∈ A ∧
        incomingAttachmentCapPoint x d a = p := by
  constructor
  · rintro ⟨hA, q, hq⟩
    obtain ⟨a, ha, hp, _⟩ :=
      twoCap_incoming_refined_overlap x d G gamma p q hq.symm
    refine ⟨a, ha, ?_, hp⟩
    rw [hp]
    exact hA
  · rintro ⟨a, ha, hA, hap⟩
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
    rw [← hap]
    exact ⟨hA, q, he.symm⟩

theorem incomingSeam_physical_image (gamma : ℝ)
    (A : Set (ActualTwoCapAttachment x d G)) :
    incomingOriginalMeasurePoint x d G ''
      ((Subtype.val : incomingOriginalMeasureCollarOpen x d → incomingCapBall) ⁻¹'
        incomingSeamBallSet x d G gamma A) =
      (Subtype.val : ASDGeometry.Complement G → Completion.Ambient d.disk) ⁻¹'
        incomingRefinedOriginalImage x d G gamma A := by
  ext q
  constructor
  · rintro ⟨p, hp, rfl⟩
    obtain ⟨a, ha, hA, hap⟩ := (incomingSeamBallSet_parameter x d G gamma A p.val).mp hp
    refine ⟨a, ha, hA, ?_⟩
    change (incomingAttachmentOriginalPoint x d G a).val =
      (actualIncomingOverlap x d G p.val).val
    rw [← hap, actualIncomingOverlap_on]
  · rintro ⟨a, ha, hA, haq⟩
    have hoff : incomingAttachmentCapPoint x d a ∉ incomingCapDivisor := by
      intro hc
      have hdiv := (actualIncomingAttachment_divisor_iff x d G a).mp hc
      rw [haq] at hdiv
      exact q.property hdiv
    let p : incomingOriginalMeasureCollarOpen x d :=
      ⟨incomingAttachmentCapPoint x d a, ⟨a, rfl⟩, hoff⟩
    refine ⟨p, ?_, ?_⟩
    · exact (incomingSeamBallSet_parameter x d G gamma A p.val).mpr ⟨a, ha, hA, rfl⟩
    · apply Subtype.ext
      change (actualIncomingOverlap x d G (incomingAttachmentCapPoint x d a)).val = q.val
      rw [actualIncomingOverlap_on]
      exact haq

local instance : MeasurableSpace incomingCapBall := borel _
local instance : BorelSpace incomingCapBall := ⟨rfl⟩

theorem incomingSeamBallSet_measurable (gamma : ℝ)
    (A : Set (ActualTwoCapAttachment x d G)) (hA : MeasurableSet A) :
    MeasurableSet (incomingSeamBallSet x d G gamma A) :=
  ((leftInclusion_isOpenEmbedding (actualTwoCapOverlap x d G)).comp
    IsOpenEmbedding.inr).continuous.measurable
      (hA.inter (retainedOriginalInclusion_isOpenEmbedding x d G gamma).isOpen_range.measurableSet)

theorem incomingSeamBallSet_subset_outer (gamma : ℝ)
    (hgamma : gamma ≤ incomingMetricUniformWidth x d)
    (A : Set (ActualTwoCapAttachment x d G)) :
    incomingSeamBallSet x d G gamma A ⊆ incomingMetricOuterCollar := by
  rintro p ⟨_, q, hq⟩
  exact twoCap_incoming_refined_outer x d G gamma hgamma p q hq.symm

universe u
variable {n : ℕ} {omega : ℝ} (S : ASDSetup.Raw.{u} d.disk n omega)
local instance : MeasurableSpace (incomingOriginalMeasureCollarOpen x d) := borel _
local instance : BorelSpace (incomingOriginalMeasureCollarOpen x d) := ⟨rfl⟩
local instance : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
local instance : BorelSpace (ASDGeometry.Complement S.completion) := ⟨rfl⟩

theorem incomingOriginalCollarBallMeasure_seam_readback (gamma : ℝ)
    (A : Set (ActualTwoCapAttachment x d S.completion)) :
    incomingOriginalCollarBallMeasure x d S (incomingSeamBallSet x d S.completion gamma A) =
      S.measure ((Subtype.val : ASDGeometry.Complement S.completion →
        Completion.Ambient d.disk) ⁻¹' incomingRefinedOriginalImage x d S.completion gamma A) := by
  exact (incomingOriginalCollarBallMeasure_apply x d S
    (incomingSeamBallSet x d S.completion gamma A)).trans
      (congrArg S.measure (incomingSeam_physical_image x d S.completion gamma A))

#print axioms incomingSeam_physical_image
#print axioms incomingSeamBallSet_subset_outer
#print axioms incomingOriginalCollarBallMeasure_seam_readback
end KnotHolonomy.ContractRevision20261111.SourceActualIncomingSeamPhysicalImage003
