import KnotHolonomy.ContractRevision20261111.SourceActualTwoCapMetricMeasure013
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
open Set Filter Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109.SourceEndpointContracts
open KnotHolonomy.ContractRevision20261110
open SourceActualIncomingBallNative001 SourceActualIncomingUnknotCollar001
open SourceActualIncomingGlobalMetric001 SourceOpenInclusionSmooth001
universe u

open KnotHolonomy.ContractRevision20261109.SourceActualSeifertCap
open SourceActualIncomingAttachment001 SourceActualCapAttachment
open SourceActualTwoCapComplement SourceActualTwoCapShrunkCover SourceActualTwoCapDivisor001
open SourceActualTwoCapGluing001
open KnotHolonomy.ContractRevision20261109.SourceOpenCollarGluing
open KnotHolonomy.Dots.Development.ImmersedCobordism
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Completion.Geometry d.disk)

theorem historicalOutgoingParameter_retainedEndpoint (γ : ℝ)
    (p : UnitS3 × capAttachmentTimeOpen x d)
    (reg : (capAttachmentCapPoint x d p).val∉sourceCapDivisor x d)
    (below : p.2.val<γ) :
    ∃ l : retainedOriginalComplementOpen x d G γ,
      retainedOriginalComplementInclusion x d G γ l=
        outgoingComplementInclusion x d G ⟨capAttachmentCapPoint x d p,reg⟩ ∧
      l.val.val=capAttachmentOriginalPoint x d G p := by
  have off : capAttachmentOriginalPoint x d G p∈originalComplementOpen x d G := by
    intro h
    apply reg
    apply (actualTwoCapDivisor_outgoing_readback x d G (capAttachmentCapPoint x d p)).mp
    rw [actualTwoCapAttachment_outgoing_identification]
    exact (actualTwoCapDivisor_right x d G _).mpr h
  let o : originalComplementOpen x d G := ⟨capAttachmentOriginalPoint x d G p,off⟩
  let l : retainedOriginalComplementOpen x d G γ :=
    ⟨o,(outgoing_parameter_mem_retained_iff x d G γ p).mpr below⟩
  exact ⟨l,Subtype.ext (actualTwoCapAttachment_outgoing_identification x d G p).symm,rfl⟩
#print axioms historicalOutgoingParameter_retainedEndpoint
def historicalOutgoingParameterWindow (β γ : ℝ) : Set (capAttachmentBall x d) :=
  capAttachmentCapPoint x d '' {p : UnitS3 × capAttachmentTimeOpen x d | p.2.val<min β γ}

theorem historicalOutgoingParameterWindow_open (β γ : ℝ) :
    IsOpen (historicalOutgoingParameterWindow x d β γ) := by
  apply (capAttachmentCapPoint_isOpenEmbedding x d).isOpenMap
  exact isOpen_lt (continuous_subtype_val.comp continuous_snd) continuous_const

theorem historicalOutgoingParameterWindow_overlap (β γ : ℝ) :
    let V0 := historicalOutgoingParameterWindow x d β γ
    let iC := outgoingComplementInclusion x d G
    let iR := retainedOriginalComplementInclusion x d G γ
    IsOpen (iC '' (Subtype.val ⁻¹' V0)) ∧ iC '' (Subtype.val ⁻¹' V0)⊆range iR := by
  have ov := historicalOutgoingParameterWindow_open x d β γ
  refine ⟨(outgoingComplementInclusion_isOpenEmbedding x d G).isOpenMap _
    (ov.preimage continuous_subtype_val),?_⟩
  rintro _ ⟨q,hq,rfl⟩
  obtain ⟨p,hp,eq⟩ := hq
  have reg : (capAttachmentCapPoint x d p).val∉sourceCapDivisor x d := by rw [eq];exact q.property
  have below : p.2.val<γ := lt_of_lt_of_le hp (min_le_right β γ)
  obtain ⟨l,el,_⟩ := historicalOutgoingParameter_retainedEndpoint x d G γ p reg below
  refine ⟨l,el.trans ?_⟩
  exact congrArg (outgoingComplementInclusion x d G) (Subtype.ext eq)

theorem historicalOutgoing_postedWindow_mem (β γ : ℝ)
    (p : UnitS3 × capAttachmentTimeOpen x d) (below : p.2.val<min β γ) :
    capAttachmentCapPoint x d p∈historicalOutgoingParameterWindow x d β γ :=
  ⟨p,below,rfl⟩
#print axioms historicalOutgoingParameterWindow_open
#print axioms historicalOutgoingParameterWindow_overlap
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
