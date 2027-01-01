import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP02CompactOriginalTruncation
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP02CapCoresCompact
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold
open scoped ContDiff Manifold InnerProductSpace
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP02
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.FloerObjects Completion
open KnotHolonomy.ContractRevision20261109 KnotHolonomy.ContractRevision20261110
open SourceEndpointContracts SourceActualCapAttachment SourceActualIncomingAttachment001
open SourceActualIncomingUnknotCollar001 SourceActualCapInteriorCollar
open SourceActualCapSphereCoordinates SourceActualCollarIdentification
open KnotHolonomy.ContractRevision20261029.ActualNegativeCollarDerivative
open KnotHolonomy.ContractRevision20261110.SourceOriginalAxisAmbientOrientation
local notation "V4" => KnotHolonomy.Dots.SharedGeometry.E4
local notation "V3" => EuclideanSpace ℝ (Fin 3)
open SourceActualTwoCapGluing001 SourceOpenCollarGluing SourceTruncatedCollarGluing
open KnotHolonomy.ContractRevision20261020.PositiveWeightSupply
open _root_.Topology
attribute [local instance] quotientTopology
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Completion.Geometry d.disk)

def compactMidpoint : ℝ := 2 + capAttachmentWidth x d / 2

def truncatedCoreToOriginal (p : originalClosedTruncation x d (compactMidpoint x d)) :
    capAttachmentOriginalPiece x d G := ⟨p.val,by
  change actualAttachedTime d.disk p.val < (1 + capAttachmentWidth x d) + 1
  have hp : actualAttachedTime d.disk p.val ≤ compactMidpoint x d := p.property
  unfold compactMidpoint at hp
  linarith [capAttachmentWidth_pos x d]⟩

theorem truncatedCoreToOriginal_continuous :
    letI := actualAmbientTopology x d G
    Continuous (truncatedCoreToOriginal x d G) := by
  letI := actualAmbientTopology x d G
  exact continuous_subtype_val.subtype_mk _

theorem originalBand_clock (side : Bool) (p : UnitS3 × capAttachmentTimeOpen x d) :
    actualAttachedTime d.disk (Geometry.GP01.actualOriginalSidePoint x d G side p).val =
      2 + p.2.val := by
  rw [Geometry.GP01.actualOriginalSidePoint_value]
  change actualAttachedTime d.disk
    (ASDGeometry.openEndMap side (Geometry.GP01.actualShiftedAttachmentParameter x d p)) = 2 + p.2.val
  rw [actualAttachedTime_openEnd_all]
  rfl

theorem largeOriginalPoint_in_collar (r : capAttachmentOriginalPiece x d G)
    (hr : compactMidpoint x d < actualAttachedTime d.disk r.val) :
    ∃ (side : Bool) (p : UnitS3 × capAttachmentTimeOpen x d),
      Geometry.GP01.actualOriginalSidePoint x d G side p = r := by
  let b := capAttachmentWidth x d
  have hb : 0 < b := capAttachmentWidth_pos x d
  have rpos : 0 < actualAttachedTime d.disk r.val := by
    unfold compactMidpoint at hr
    linarith
  obtain ⟨side,p,hp⟩ := exists_actualOpenEnd_of_attachedTime_pos d.disk r.val rpos
  have ht : actualAttachedTime d.disk r.val = p.2.val := by
    rw [←hp,actualAttachedTime_openEnd_all]
  have hcut : actualAttachedTime d.disk r.val < (1+b)+1 := r.property
  let t : capAttachmentTimeOpen x d := ⟨p.2.val-2,by
    change 0 < p.2.val-2 ∧ p.2.val-2 < b
    unfold compactMidpoint at hr
    constructor <;> linarith⟩
  refine ⟨side,(p.1,t),Subtype.ext ?_⟩
  rw [Geometry.GP01.actualOriginalSidePoint_value]
  have he : Geometry.GP01.actualShiftedAttachmentParameter x d (p.1,t) = p := by
    apply Prod.ext
    · rfl
    · apply Subtype.ext
      change 2 + (p.2.val - 2) = p.2.val
      ring
  change ASDGeometry.openEndMap side (Geometry.GP01.actualShiftedAttachmentParameter x d (p.1,t)) = _
  rw [he]
  exact hp

/-- Compactness on the SAME original quotient, from the two actual capped
cores and the compact closed truncation of the original core/cylinders. -/
theorem actualQuotient_compact : CompactSpace (ActualTwoCapAttachment x d G) := by
  letI := actualAmbientTopology x d G
  let b := capAttachmentWidth x d
  let δ := b / 2
  have hb : 0 < b := capAttachmentWidth_pos x d
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hδb : δ < b := by dsimp [δ]; linarith
  have hL : 0 ≤ compactMidpoint x d := by unfold compactMidpoint; linarith
  let e := actualTwoCapOverlap x d G
  let f : originalClosedTruncation x d (compactMidpoint x d) → ActualTwoCapAttachment x d G :=
    rightInclusion e ∘ truncatedCoreToOriginal x d G
  let o : outgoingCappedCore x d δ → ActualTwoCapAttachment x d G :=
    fun p => outgoingInclusion x d G ⟨p.val,outgoingCappedCore_sub_ball x d δ hδ p.property⟩
  let i : incomingCappedCore → ActualTwoCapAttachment x d G :=
    fun p => incomingInclusion x d G ⟨p.val,incomingCappedCore_sub_ball p.property⟩
  letI := isCompact_iff_compactSpace.mp (originalClosedTruncation_compact x d G _ hL)
  letI := isCompact_iff_compactSpace.mp (outgoingCappedCore_compact x d δ)
  letI := isCompact_iff_compactSpace.mp incomingCappedCore_compact
  have hf : IsCompact (range f) := isCompact_range
    ((rightInclusion_isOpenEmbedding e).continuous.comp (truncatedCoreToOriginal_continuous x d G))
  have ho : IsCompact (range o) := isCompact_range
    ((outgoingInclusion_open x d G).continuous.comp (continuous_subtype_val.subtype_mk _))
  have hi : IsCompact (range i) := isCompact_range
    ((incomingInclusion_open x d G).continuous.comp (continuous_subtype_val.subtype_mk _))
  suffices hc : (univ : Set (ActualTwoCapAttachment x d G)) = range f ∪ range o ∪ range i by
    apply isCompact_univ_iff.mp
    rw [hc]
    exact (hf.union ho).union hi
  symm
  apply eq_univ_of_forall
  intro z
  obtain ⟨p,rfl⟩ := collarQuotient_surjective e z
  rcases p with (p|p)|r
  · rcases outgoingBall_compact_or_collar x d δ hδb p with hp | ⟨q,hq,heq⟩
    · exact Or.inl (Or.inr ⟨⟨p.val,hp⟩,rfl⟩)
    · apply Or.inl ∘ Or.inl
      let q' := capAttachmentOriginalPoint x d G q
      have hcl : q'.val ∈ originalClosedTruncation x d (compactMidpoint x d) := by
        change actualAttachedTime d.disk (Geometry.GP01.actualOriginalSidePoint x d G true q).val ≤ compactMidpoint x d
        rw [originalBand_clock]
        change 2 + q.2.val ≤ 2 + capAttachmentWidth x d / 2
        change q.2.val < capAttachmentWidth x d / 2 at hq
        linarith
      refine ⟨⟨q'.val,hcl⟩,?_⟩
      rw [←heq]
      exact (actualTwoCapAttachment_outgoing_identification x d G q).symm
  · rcases incomingBall_compact_or_collar x d p with hp | ⟨q,hq,heq⟩
    · exact Or.inr ⟨⟨p.val,hp⟩,rfl⟩
    · apply Or.inl ∘ Or.inl
      let q' := incomingAttachmentOriginalPoint x d G q
      have hcl : q'.val ∈ originalClosedTruncation x d (compactMidpoint x d) := by
        change actualAttachedTime d.disk (Geometry.GP01.actualOriginalSidePoint x d G false q).val ≤ compactMidpoint x d
        rw [originalBand_clock]
        change 2 + q.2.val ≤ 2 + capAttachmentWidth x d / 2
        change q.2.val < capAttachmentWidth x d / 2 at hq
        linarith
      refine ⟨⟨q'.val,hcl⟩,?_⟩
      rw [←heq]
      exact (actualTwoCapAttachment_incoming_identification x d G q).symm
  · by_cases hr : r.val ∈ originalClosedTruncation x d (compactMidpoint x d)
    · exact Or.inl (Or.inl ⟨⟨r.val,hr⟩,rfl⟩)
    · have ht : compactMidpoint x d < actualAttachedTime d.disk r.val := lt_of_not_ge hr
      obtain ⟨side,p,hp⟩ := largeOriginalPoint_in_collar x d G r ht
      cases side
      · have hp' : incomingAttachmentOriginalPoint x d G p = r := hp
        have hcap : (incomingAttachmentCapPoint x d p).val ∈ incomingCappedCore := by
          rcases incomingBall_compact_or_collar x d (incomingAttachmentCapPoint x d p) with h | ⟨q,hq,heq⟩
          · exact h
          · have he := (incomingAttachmentCapPoint_isOpenEmbedding x d).injective heq
            subst q
            rw [←hp',show (incomingAttachmentOriginalPoint x d G p).val =
              (Geometry.GP01.actualOriginalSidePoint x d G false p).val from rfl,originalBand_clock] at ht
            change 2 + capAttachmentWidth x d / 2 < 2 + p.2.val at ht
            change p.2.val < capAttachmentWidth x d / 2 at hq
            exfalso
            linarith
        exact Or.inr ⟨⟨(incomingAttachmentCapPoint x d p).val,hcap⟩,
          (actualTwoCapAttachment_incoming_identification x d G p).trans (congrArg (rightInclusion e) hp')⟩
      · have hp' : capAttachmentOriginalPoint x d G p = r := hp
        have hcap : (capAttachmentCapPoint x d p).val ∈ outgoingCappedCore x d δ := by
          rcases outgoingBall_compact_or_collar x d δ hδb (capAttachmentCapPoint x d p) with h | ⟨q,hq,heq⟩
          · exact h
          · have he := (capAttachmentCapPoint_isOpenEmbedding x d).injective heq
            subst q
            rw [←hp',show (capAttachmentOriginalPoint x d G p).val =
              (Geometry.GP01.actualOriginalSidePoint x d G true p).val from rfl,originalBand_clock] at ht
            change 2 + capAttachmentWidth x d / 2 < 2 + p.2.val at ht
            change p.2.val < capAttachmentWidth x d / 2 at hq
            exfalso
            linarith
        exact Or.inl (Or.inr ⟨⟨(capAttachmentCapPoint x d p).val,hcap⟩,
          (actualTwoCapAttachment_outgoing_identification x d G p).trans (congrArg (rightInclusion e) hp')⟩)

#print axioms actualQuotient_compact
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP02
