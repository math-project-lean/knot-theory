import CT09SamePrismNaturality
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
open Set Topology Function Manifold CategoryTheory AlgebraicTopology DifferentialGeometry.Topology
open scoped unitInterval Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.CT09ActualPositiveCapEndpoint
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects Completion ExceptionalPairing
open KnotHolonomy.ContractRevision20261109 KnotHolonomy.ContractRevision20261110
open KnotHolonomy.ContractRevision20261020.PositiveWeightSupply
open SourceEndpointContracts SourceActualCapAttachment SourceActualTwoCapGluing001
open SourceActualIncomingAttachment001 SourceOpenCollarGluing SourceTruncatedCollarGluing
open GP031045V2 GP031047 GP031048 GP031049 GP031050 GP031053 GP031055 GP031058
open CT01CurrentActualAmbientOpenCover CT01CurrentAmbientRetainedOpenSDR
open CT01OriginalRetainedSignedSuppliers CT01OriginalRetainedCylinderRestriction
attribute [local instance] quotientTopology

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Geometry d.disk)
local notation "T" => capAttachmentTimeOpen x d
local notation "X" => ActualTwoCapAttachment x d G
local notation "U" => ↥(ambientRetainedOpen x d G)
local notation "V" => ↥(ambientCapsOpen x d G)
local notation "J" => AmbientBoundary d.disk
local notation "M" => capAttachmentOriginalPiece x d G
local notation "E" => ct01CurrentRetainedOpenChart x d G
local notation "R" => originalSurfacePortion x d G
local notation "e" => actualTwoCapOverlap x d G

private def clock (t : T) : EndTime :=
  ⟨2+t.val,by
    change 0 ≤ (2:ℝ)+t.val
    linarith [t.property.1]⟩

private def positiveBoundaryPiece (t : T) : C(J,M) := by
  have hm (b : J) : ambientEnd d.disk (b,clock x d t) ∈ (M : Set (Ambient d.disk)) := by
    change actualAttachedTime d.disk (ambientEnd d.disk (b,clock x d t)) <
      (1+capAttachmentWidth x d)+1
    change 2+t.val < (1+capAttachmentWidth x d)+1
    have ht := t.property.2
    linarith
  have c : Continuous (fun b : J => ambientEnd d.disk (b,clock x d t)) :=
    (continuous_quot_mk.comp continuous_inr).comp (continuous_id.prodMk continuous_const)
  exact ⟨fun b => ⟨ambientEnd d.disk (b,clock x d t),hm b⟩, c.subtype_mk hm⟩

/-- The actual original boundary point at precisely the selected positive clock. -/
def actualCT09PositiveRetainedBoundary (t : T) :
    let := actualAmbientTopology x d G
    C(J,U) := by
  let := actualAmbientTopology x d G
  exact (⟨E,(E).continuous⟩ : C(M,U)).comp (positiveBoundaryPiece x d G t)

/-- The very same posted positive endpoint factors through the genuine cap open.
No assertion about the interior of the trace or the zero-clock endpoint. -/
theorem actual_CT09_positive_boundary_posts_in_caps (t : T) :
    let := actualAmbientTopology x d G
    ∃ c : C(J,V), ∀ b, (c b).val = (actualCT09PositiveRetainedBoundary x d G t b).val := by
  let := actualAmbientTopology x d G
  let F := actualCT09PositiveRetainedBoundary x d G t
  have h (b : J) : (F b).val ∈ ambientCapsOpen x d G := by
    have hb := b.property
    change b.val ∈ (𝓡∂ 4).boundary (GlobalBlowup d.disk) at hb
    rw [global_boundary_collar_ends d.disk] at hb
    rcases hb with ⟨θ,hθ⟩ | ⟨θ,hθ⟩
    · have he : outerBoundary d.disk θ = b := Subtype.ext hθ
      refine ⟨Sum.inl (capAttachmentCapPoint x d (θ,t)),?_⟩
      rw [actualTwoCapAttachment_outgoing_identification]
      apply congrArg (rightInclusion e)
      apply Subtype.ext
      change ambientEnd d.disk (outerBoundary d.disk θ,clock x d t) = ambientEnd d.disk (b,clock x d t)
      rw [he]
    · have he : innerBoundary d.disk θ = b := Subtype.ext hθ
      refine ⟨Sum.inr (incomingAttachmentCapPoint x d (θ,t)),?_⟩
      rw [actualTwoCapAttachment_incoming_identification]
      apply congrArg (rightInclusion e)
      apply Subtype.ext
      change ambientEnd d.disk (innerBoundary d.disk θ,clock x d t) = ambientEnd d.disk (b,clock x d t)
      rw [he]
  exact ⟨⟨fun b => ⟨(F b).val,h b⟩,(continuous_subtype_val.comp F.continuous).subtype_mk h⟩,fun _ => rfl⟩

/-- The two literal selected source circles feed that one ambient boundary map,
without replacing their angular coordinate or time. -/
theorem actual_CT09_positive_boundary_retained_source_posts (t : T) (θ : Circle) :
    let := actualAmbientTopology x d G
    E (originalSurfacePointInPiece x d G (exactCT08IncomingClock x d G t (1,θ))) =
       actualCT09PositiveRetainedBoundary x d G t (boundarySurfaceMap d.disk (innerSourceBoundary d.disk θ)) ∧
    E (originalSurfacePointInPiece x d G (outgoingOriginalCylinder x d G t (1,θ))) =
       actualCT09PositiveRetainedBoundary x d G t (boundarySurfaceMap d.disk (outerSourceBoundary d.disk θ)) := by
  let := actualAmbientTopology x d G
  let s : EndTime := ⟨(1:ℝ)*(2+t.val),by
    change 0 ≤ (1:ℝ)*(2+t.val)
    linarith [t.property.1]⟩
  have hs : s = clock x d t := Subtype.ext (one_mul _)
  constructor
  · apply congrArg E
    apply Subtype.ext
    have h : (originalSurfacePointInPiece x d G (exactCT08IncomingClock x d G t (1,θ))).val =
      ambientEnd d.disk (boundarySurfaceMap d.disk (innerSourceBoundary d.disk θ),s) := surfaceMap_end d.disk _
    rw [hs] at h
    exact h
  · apply congrArg E
    apply Subtype.ext
    have h : (originalSurfacePointInPiece x d G (outgoingOriginalCylinder x d G t (1,θ))).val =
      ambientEnd d.disk (boundarySurfaceMap d.disk (outerSourceBoundary d.disk θ),s) := surfaceMap_end d.disk _
    rw [hs] at h
    exact h

#print axioms actual_CT09_positive_boundary_posts_in_caps
#print axioms actual_CT09_positive_boundary_retained_source_posts
end KnotHolonomy.ContractRevision20261117.SourceForward0306.CT09ActualPositiveCapEndpoint
