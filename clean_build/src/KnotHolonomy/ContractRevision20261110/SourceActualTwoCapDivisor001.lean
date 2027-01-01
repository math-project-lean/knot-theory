import KnotHolonomy.ContractRevision20261110.SourceActualTwoCapCompact001

/-! The closed divisor in the SAME actual two-cap quotient. Every inclusion
reads back exactly the original surface, outgoing SOURCE cap divisor, or
fixed incoming unknot disk. The axes are retained. Closedness and compactness
follow from the actual quotient topology and the proved piece compatibility. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 1024
set_option maxRecDepth 4096
open Set Function Manifold Topology Metric
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261110.SourceActualTwoCapDivisor001
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts SourceOpenCollarGluing SourceActualSeifertCap
open SourceActualCapAttachment SourceActualIncomingUnknotCollar001
open SourceActualIncomingAttachment001 SourceActualTwoCapGluing001 SourceActualTwoCapCompact001

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Completion.Geometry d.disk)

def twoCapPieceDivisor : Set (actualTwoCapPieces x d) :=
  {z | match z with
    | .inl y => y.val ∈ sourceCapDivisor x d
    | .inr y => y ∈ incomingCapDivisor}

def twoCapOriginalDivisor : Set (capAttachmentOriginalPiece x d G) :=
  {q | q.val ∈ range (Completion.surfaceMap d.disk)}

theorem twoCapPieceDivisor_isClosed : IsClosed (twoCapPieceDivisor x d) := by
  apply isClosed_sum_iff.mpr
  constructor
  · exact (sourceCapDivisor_closed x d).preimage continuous_subtype_val
  · have h2 : Continuous (fun y : incomingCapBall => y.val 2) :=
      (EuclideanSpace.proj 2).continuous.comp continuous_subtype_val
    have h3 : Continuous (fun y : incomingCapBall => y.val 3) :=
      (EuclideanSpace.proj 3).continuous.comp continuous_subtype_val
    exact (isClosed_eq h2 continuous_const).inter (isClosed_eq h3 continuous_const)

theorem twoCapOriginalDivisor_isClosed : IsClosed (twoCapOriginalDivisor x d G) :=
  G.surfaceClosed.preimage continuous_subtype_val

theorem actualTwoCapOverlap_divisor_iff (z : actualTwoCapPieces x d)
    (hz : z ∈ (actualTwoCapOverlap x d G).source) :
    z ∈ twoCapPieceDivisor x d ↔ actualTwoCapOverlap x d G z ∈ twoCapOriginalDivisor x d G := by
  rw [actualTwoCapOverlap_source] at hz
  obtain ⟨p,rfl⟩ := hz
  rw [actualTwoCapOverlap_on]
  cases p with
  | inl p => exact actualCapAttachment_divisor_iff x d G p
  | inr p => exact actualIncomingAttachment_divisor_iff x d G p

def actualTwoCapDivisor : Set (ActualTwoCapAttachment x d G) :=
  leftInclusion (actualTwoCapOverlap x d G) '' twoCapPieceDivisor x d ∪
    rightInclusion (actualTwoCapOverlap x d G) '' twoCapOriginalDivisor x d G

theorem actualTwoCapDivisor_left (z : actualTwoCapPieces x d) :
    leftInclusion (actualTwoCapOverlap x d G) z ∈ actualTwoCapDivisor x d G ↔
      z ∈ twoCapPieceDivisor x d := by
  constructor
  · rintro (⟨w,hw,hEq⟩ | ⟨q,hq,hEq⟩)
    · have he := leftInclusion_injective (actualTwoCapOverlap x d G) hEq
      exact he ▸ hw
    · have he := (left_right_eq_iff (actualTwoCapOverlap x d G) z q).mp hEq.symm
      apply (actualTwoCapOverlap_divisor_iff x d G z he.1).mpr
      exact he.2.symm ▸ hq
  · intro hz
    exact Or.inl ⟨z,hz,rfl⟩

theorem actualTwoCapDivisor_right (q : capAttachmentOriginalPiece x d G) :
    rightInclusion (actualTwoCapOverlap x d G) q ∈ actualTwoCapDivisor x d G ↔
      q ∈ twoCapOriginalDivisor x d G := by
  constructor
  · rintro (⟨z,hz,hEq⟩ | ⟨w,hw,hEq⟩)
    · have he := (left_right_eq_iff (actualTwoCapOverlap x d G) z q).mp hEq
      exact he.2 ▸ (actualTwoCapOverlap_divisor_iff x d G z he.1).mp hz
    · have he := rightInclusion_injective (actualTwoCapOverlap x d G) hEq
      exact he ▸ hw
  · intro hq
    exact Or.inr ⟨q,hq,rfl⟩

theorem actualTwoCapDivisor_isClosed : IsClosed (actualTwoCapDivisor x d G) := by
  apply (collarQuotient_isQuotientMap (actualTwoCapOverlap x d G)).isClosed_preimage.mp
  apply isClosed_sum_iff.mpr
  have hleft : Sum.inl ⁻¹' (collarQuotient (actualTwoCapOverlap x d G) ⁻¹'
      actualTwoCapDivisor x d G)=twoCapPieceDivisor x d :=
    Set.ext (actualTwoCapDivisor_left x d G)
  have hright : Sum.inr ⁻¹' (collarQuotient (actualTwoCapOverlap x d G) ⁻¹'
      actualTwoCapDivisor x d G)=twoCapOriginalDivisor x d G :=
    Set.ext (actualTwoCapDivisor_right x d G)
  rw [hleft,hright]
  exact ⟨twoCapPieceDivisor_isClosed x d,twoCapOriginalDivisor_isClosed x d G⟩

theorem actualTwoCapDivisor_isCompact : IsCompact (actualTwoCapDivisor x d G) := by
  letI := actualTwoCapAttachment_compactSpace x d G
  exact (actualTwoCapDivisor_isClosed x d G).isCompact

theorem actualTwoCapDivisor_original_readback (q : capAttachmentOriginalPiece x d G) :
    rightInclusion (actualTwoCapOverlap x d G) q ∈ actualTwoCapDivisor x d G ↔
      q.val ∈ range (Completion.surfaceMap d.disk) := actualTwoCapDivisor_right x d G q

theorem actualTwoCapDivisor_outgoing_readback (y : capAttachmentBall x d) :
    leftInclusion (actualTwoCapOverlap x d G) (.inl y) ∈ actualTwoCapDivisor x d G ↔
      y.val ∈ sourceCapDivisor x d := actualTwoCapDivisor_left x d G (.inl y)

theorem actualTwoCapDivisor_incoming_readback (y : incomingCapBall) :
    leftInclusion (actualTwoCapOverlap x d G) (.inr y) ∈ actualTwoCapDivisor x d G ↔
      y.val 2=0 ∧ y.val 3=0 := actualTwoCapDivisor_left x d G (.inr y)

#print axioms actualTwoCapDivisor_isClosed
#print axioms actualTwoCapDivisor_original_readback
#print axioms actualTwoCapDivisor_incoming_readback
end KnotHolonomy.ContractRevision20261110.SourceActualTwoCapDivisor001
