import KnotHolonomy.ContractRevision20261110.SourceActualTwoCapComplement

/-!
Shrinking the retained original chart does not change the SAME two-cap X
or its divisor complement M. For every positive beta, the original part
with attached time < 2 + beta and the unchanged two cap charts still cover.
Thus a metric/gauge collar width chosen after the original S-dependent
boundary germ does not require a new quotient or a new physical core.
This file only supplies the exact geometric cover and readback. It does
not manufacture a seam gauge or claim a glued analytic operator.
-/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 1024
set_option maxRecDepth 4096
open Set Function Manifold Topology
open scoped Topology Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261110.SourceActualTwoCapShrunkCover
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261020.PositiveWeightSupply
open KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts SourceOpenCollarGluing SourceActualCollarIdentification
open SourceActualSeifertCap SourceActualCapAttachment SourceActualIncomingUnknotCollar001
open SourceActualIncomingAttachment001 SourceActualTwoCapGluing001 SourceActualTwoCapDivisor001
open SourceActualTwoCapComplement

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Completion.Geometry d.disk)

/-- Every original point beyond time 2 is already in one of the SAME
two cap images, by its actual original end coordinate. -/
theorem originalExterior_in_cap_images (y : capAttachmentOriginalPiece x d G)
    (hy : 2 < actualAttachedTime d.disk y.val) :
    rightInclusion (actualTwoCapOverlap x d G) y ∈
      range (leftInclusion (actualTwoCapOverlap x d G) ∘ Sum.inl) ∪
        range (leftInclusion (actualTwoCapOverlap x d G) ∘ Sum.inr) := by
  obtain ⟨side, p, hp⟩ := exists_actualOpenEnd_of_attachedTime_pos d.disk y.val (by linarith)
  have hptime : p.2.val = actualAttachedTime d.disk y.val := by
    rw [← hp, actualAttachedTime_openEnd_all]
  have hlo : 0 < p.2.val - 2 := by rw [hptime]; linarith
  have hhi : p.2.val - 2 < capAttachmentWidth x d := by
    rw [hptime]
    have h := y.property
    change actualAttachedTime d.disk y.val < (1 + capAttachmentWidth x d) + 1 at h
    linarith
  let q : UnitS3 × capAttachmentTimeOpen x d := (p.1, ⟨p.2.val - 2, hlo, hhi⟩)
  have hqt : capAttachmentShift x d q.2 = p.2 := by
    apply Subtype.ext
    change 2 + (p.2.val - 2) = p.2.val
    ring
  cases side with
  | false =>
      have he : incomingAttachmentOriginalPoint x d G q = y := by
        apply Subtype.ext
        change ASDGeometry.openEndMap false (q.1, capAttachmentShift x d q.2) = y.val
        rw [hqt]
        exact hp
      exact Or.inr ⟨incomingAttachmentCapPoint x d q,
        (actualTwoCapAttachment_incoming_identification x d G q).trans
          (congrArg (rightInclusion (actualTwoCapOverlap x d G)) he)⟩
  | true =>
      have he : capAttachmentOriginalPoint x d G q = y := by
        apply Subtype.ext
        change ASDGeometry.openEndMap true (q.1, capAttachmentShift x d q.2) = y.val
        rw [hqt]
        exact hp
      exact Or.inl ⟨capAttachmentCapPoint x d q,
        (actualTwoCapAttachment_outgoing_identification x d G q).trans
          (congrArg (rightInclusion (actualTwoCapOverlap x d G)) he)⟩

def retainedOriginalOpen (beta : ℝ) : TopologicalSpace.Opens (capAttachmentOriginalPiece x d G) :=
  ⟨{y | actualAttachedTime d.disk y.val < 2 + beta},
    isOpen_lt ((actualAttachedTime_continuous d.disk).comp continuous_subtype_val) continuous_const⟩

def retainedOriginalInclusion (beta : ℝ) (y : retainedOriginalOpen x d G beta) :
    ActualTwoCapAttachment x d G := rightInclusion (actualTwoCapOverlap x d G) y.val

theorem retainedOriginalInclusion_isOpenEmbedding (beta : ℝ) :
    IsOpenEmbedding (retainedOriginalInclusion x d G beta) :=
  (rightInclusion_isOpenEmbedding (actualTwoCapOverlap x d G)).comp
    (retainedOriginalOpen x d G beta).isOpen.isOpenEmbedding_subtypeVal

theorem originalCore_mem_retained (beta : ℝ) (hbeta : 0 < beta)
    (y : capAttachmentOriginalPiece x d G) (hy : actualAttachedTime d.disk y.val ≤ 2) :
    y ∈ retainedOriginalOpen x d G beta := by
  change actualAttachedTime d.disk y.val < 2 + beta
  linarith

theorem outgoing_parameter_mem_retained_iff (beta : ℝ) (p : UnitS3 × capAttachmentTimeOpen x d) :
    capAttachmentOriginalPoint x d G p ∈ retainedOriginalOpen x d G beta ↔ p.2.val < beta := by
  change actualAttachedTime d.disk (ASDGeometry.openEndMap true (p.1, capAttachmentShift x d p.2))
    < 2 + beta ↔ p.2.val < beta
  rw [actualAttachedTime_openEnd_all]
  change 2 + p.2.val < 2 + beta ↔ p.2.val < beta
  exact add_lt_add_iff_left 2

theorem incoming_parameter_mem_retained_iff (beta : ℝ) (p : UnitS3 × capAttachmentTimeOpen x d) :
    incomingAttachmentOriginalPoint x d G p ∈ retainedOriginalOpen x d G beta ↔ p.2.val < beta := by
  change actualAttachedTime d.disk (ASDGeometry.openEndMap false (p.1, capAttachmentShift x d p.2))
    < 2 + beta ↔ p.2.val < beta
  rw [actualAttachedTime_openEnd_all]
  change 2 + p.2.val < 2 + beta ↔ p.2.val < beta
  exact add_lt_add_iff_left 2

theorem actualTwoCap_shrunk_three_piece_cover (beta : ℝ) (hbeta : 0 < beta) :
    range (leftInclusion (actualTwoCapOverlap x d G) ∘ Sum.inl) ∪
      range (leftInclusion (actualTwoCapOverlap x d G) ∘ Sum.inr) ∪
        range (retainedOriginalInclusion x d G beta) = univ := by
  apply Set.eq_univ_iff_forall.mpr
  intro z
  refine Quotient.inductionOn z ?_
  rintro ((a | b) | y)
  · exact Or.inl (Or.inl ⟨a, rfl⟩)
  · exact Or.inl (Or.inr ⟨b, rfl⟩)
  · by_cases hy : actualAttachedTime d.disk y.val < 2 + beta
    · exact Or.inr ⟨⟨y, hy⟩, rfl⟩
    · exact Or.inl (originalExterior_in_cap_images x d G y (by linarith))

def retainedOriginalComplementOpen (beta : ℝ) : TopologicalSpace.Opens (originalComplementOpen x d G) :=
  ⟨{y | actualAttachedTime d.disk y.val.val < 2 + beta},
    isOpen_lt ((actualAttachedTime_continuous d.disk).comp
      (continuous_subtype_val.comp continuous_subtype_val)) continuous_const⟩

def retainedOriginalComplementInclusion (beta : ℝ)
    (y : retainedOriginalComplementOpen x d G beta) : ActualTwoCapComplement x d G :=
  originalComplementInclusion x d G y.val

theorem retainedOriginalComplementInclusion_isOpenEmbedding (beta : ℝ) :
    IsOpenEmbedding (retainedOriginalComplementInclusion x d G beta) :=
  (originalComplementInclusion_isOpenEmbedding x d G).comp
    (retainedOriginalComplementOpen x d G beta).isOpen.isOpenEmbedding_subtypeVal

theorem complement_originalExterior_in_cap_images (y : originalComplementOpen x d G)
    (hy : 2 < actualAttachedTime d.disk y.val.val) :
    originalComplementInclusion x d G y ∈ range (outgoingComplementInclusion x d G) ∪
      range (incomingComplementInclusion x d G) := by
  rcases originalExterior_in_cap_images x d G y.val hy with ⟨p, hp⟩ | ⟨p, hp⟩
  · have hpn : p.val ∉ sourceCapDivisor x d := by
      intro h
      apply y.property
      apply (actualTwoCapDivisor_right x d G y.val).mp
      rw [← hp]
      exact (actualTwoCapDivisor_outgoing_readback x d G p).mpr h
    exact Or.inl ⟨⟨p, hpn⟩, Subtype.ext hp⟩
  · have hpn : p ∉ incomingCapDivisor := by
      intro h
      apply y.property
      apply (actualTwoCapDivisor_right x d G y.val).mp
      rw [← hp]
      exact (actualTwoCapDivisor_incoming_readback x d G p).mpr h
    exact Or.inr ⟨⟨p, hpn⟩, Subtype.ext hp⟩

theorem complement_shrunk_three_piece_cover (beta : ℝ) (hbeta : 0 < beta) :
    range (outgoingComplementInclusion x d G) ∪ range (incomingComplementInclusion x d G) ∪
      range (retainedOriginalComplementInclusion x d G beta) = univ := by
  apply Set.eq_univ_iff_forall.mpr
  intro z
  have hz : z ∈ range (outgoingComplementInclusion x d G) ∪
      range (incomingComplementInclusion x d G) ∪ range (originalComplementInclusion x d G) := by
    rw [complement_three_piece_cover]
    exact mem_univ z
  rcases hz with (h | ⟨y, rfl⟩)
  · exact Or.inl h
  · by_cases hy : actualAttachedTime d.disk y.val.val < 2 + beta
    · exact Or.inr ⟨⟨y, hy⟩, rfl⟩
    · exact Or.inl (complement_originalExterior_in_cap_images x d G y (by linarith))

#print axioms actualTwoCap_shrunk_three_piece_cover
#print axioms complement_shrunk_three_piece_cover
#print axioms originalCore_mem_retained
end KnotHolonomy.ContractRevision20261110.SourceActualTwoCapShrunkCover
