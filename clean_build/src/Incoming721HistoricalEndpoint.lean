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

open SourceActualIncomingAttachment001 SourceActualCapAttachment
open SourceActualTwoCapComplement SourceActualTwoCapShrunkCover SourceActualTwoCapDivisor001
open SourceActualTwoCapGluing001
open KnotHolonomy.ContractRevision20261109.SourceOpenCollarGluing
open KnotHolonomy.Dots.Development.ImmersedCobordism
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Completion.Geometry d.disk)

theorem historicalIncomingParameter_retainedEndpoint (γ : ℝ)
    (p : UnitS3 × capAttachmentTimeOpen x d)
    (reg : incomingAttachmentCapPoint x d p∉incomingCapDivisor)
    (below : p.2.val<γ) :
    ∃ l : retainedOriginalComplementOpen x d G γ,
      retainedOriginalComplementInclusion x d G γ l=
        incomingComplementInclusion x d G ⟨incomingAttachmentCapPoint x d p,reg⟩ ∧
      l.val.val=incomingAttachmentOriginalPoint x d G p := by
  have off : incomingAttachmentOriginalPoint x d G p∈originalComplementOpen x d G := by
    intro h
    apply reg
    apply (actualTwoCapDivisor_incoming_readback x d G (incomingAttachmentCapPoint x d p)).mp
    rw [actualTwoCapAttachment_incoming_identification]
    exact (actualTwoCapDivisor_right x d G _).mpr h
  let o : originalComplementOpen x d G := ⟨incomingAttachmentOriginalPoint x d G p,off⟩
  let l : retainedOriginalComplementOpen x d G γ :=
    ⟨o,(incoming_parameter_mem_retained_iff x d G γ p).mpr below⟩
  exact ⟨l,Subtype.ext (actualTwoCapAttachment_incoming_identification x d G p).symm,rfl⟩
#print axioms historicalIncomingParameter_retainedEndpoint
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
