import KnotHolonomy.ContractRevision20261110.SourceActualTwoCapGluing001
noncomputable section
set_option autoImplicit false
open Set Function
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.ContractRevision20261109.SourceEndpointContracts
open KnotHolonomy.ContractRevision20261110.SourceActualCapAttachment
open KnotHolonomy.ContractRevision20261110.SourceActualTwoCapGluing001
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Completion.Geometry d.disk)
/-- The actual two-sided annular seam graph, not a substituted cover. -/
def ActualTwoCapSeamGraph :=
  {z : actualTwoCapPieces x d × capAttachmentOriginalPiece x d G //
    z.1 ∈ (actualTwoCapOverlap x d G).source ∧
    actualTwoCapOverlap x d G z.1 = z.2}

def actualTwoCapSeamParameter (p : actualTwoCapParameters x d) : ActualTwoCapSeamGraph x d G :=
  ⟨(actualTwoCapPoint x d p,actualTwoCapOriginalPoint x d G p),by
    constructor
    · rw [actualTwoCapOverlap_source]
      exact mem_range_self p
    · exact actualTwoCapOverlap_on x d G p⟩

theorem actualTwoCapSeamParameter_bijective : Bijective (actualTwoCapSeamParameter x d G) := by
  constructor
  · intro p q h
    apply (actualTwoCapPoint_isOpenEmbedding x d).injective
    exact congrArg (fun z : ActualTwoCapSeamGraph x d G => z.val.1) h
  · intro z
    have hz : z.val.1 ∈ range (actualTwoCapPoint x d) :=
      (le_of_eq (actualTwoCapOverlap_source x d G)) z.property.1
    obtain ⟨p,hp⟩ := hz
    refine ⟨p,Subtype.ext (Prod.ext hp ?_)⟩
    change actualTwoCapOriginalPoint x d G p = z.val.2
    exact (actualTwoCapOverlap_on x d G p).symm.trans
      ((congrArg (actualTwoCapOverlap x d G) hp).trans z.property.2)

/-- Both outgoing and incoming collars are retained by the sum parameter. -/
def actualTwoCapSeamParameterEquiv : actualTwoCapParameters x d ≃ ActualTwoCapSeamGraph x d G :=
  Equiv.ofBijective (actualTwoCapSeamParameter x d G) (actualTwoCapSeamParameter_bijective x d G)
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01

#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01.actualTwoCapSeamParameter_bijective
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01.actualTwoCapSeamParameterEquiv
