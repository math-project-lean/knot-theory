import Incoming721HistoricalEndpoint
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

open SourceActualIncomingAttachment001 SourceActualCapAttachment
open SourceActualTwoCapComplement SourceActualTwoCapShrunkCover SourceActualTwoCapDivisor001
open SourceActualTwoCapGluing001
open KnotHolonomy.ContractRevision20261109.SourceOpenCollarGluing
open KnotHolonomy.Dots.Development.ImmersedCobordism
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Completion.Geometry d.disk)

def historicalIncomingParameterWindow (β γ : ℝ) : Set incomingCapBall :=
  incomingAttachmentCapPoint x d '' {p : UnitS3 × capAttachmentTimeOpen x d | p.2.val<min β γ}

theorem historicalIncomingParameterWindow_open (β γ : ℝ) :
    IsOpen (historicalIncomingParameterWindow x d β γ) := by
  apply (incomingAttachmentCapPoint_isOpenEmbedding x d).isOpenMap
  exact isOpen_lt (continuous_subtype_val.comp continuous_snd) continuous_const

theorem historicalIncomingParameterWindow_overlap (β γ : ℝ) :
    let V0 := historicalIncomingParameterWindow x d β γ
    let iC := incomingComplementInclusion x d G
    let iR := retainedOriginalComplementInclusion x d G γ
    IsOpen (iC '' (Subtype.val ⁻¹' V0)) ∧ iC '' (Subtype.val ⁻¹' V0)⊆range iR := by
  have ov := historicalIncomingParameterWindow_open x d β γ
  refine ⟨(incomingComplementInclusion_isOpenEmbedding x d G).isOpenMap _
    (ov.preimage continuous_subtype_val),?_⟩
  rintro _ ⟨q,hq,rfl⟩
  obtain ⟨p,hp,eq⟩ := hq
  have reg : incomingAttachmentCapPoint x d p∉incomingCapDivisor := by rw [eq];exact q.property
  have below : p.2.val<γ := lt_of_lt_of_le hp (min_le_right β γ)
  obtain ⟨l,el,_⟩ := historicalIncomingParameter_retainedEndpoint x d G γ p reg below
  refine ⟨l,el.trans ?_⟩
  exact congrArg (incomingComplementInclusion x d G) (Subtype.ext eq)

theorem historicalIncoming_postedWindow_mem (β γ : ℝ)
    (p : UnitS3 × capAttachmentTimeOpen x d) (below : p.2.val<min β γ) :
    incomingAttachmentCapPoint x d p∈historicalIncomingParameterWindow x d β γ :=
  ⟨p,below,rfl⟩
#print axioms historicalIncomingParameterWindow_open
#print axioms historicalIncomingParameterWindow_overlap
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
