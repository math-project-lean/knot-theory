import CT01CurrentSourceCompactIntersectionLiteralCircles
import CT01CurrentFixedClockSeamHomeomorph
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
open Set Function Metric Manifold Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01CurrentLiteralSourceCircleHomeomorph
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects Completion
open KnotHolonomy.ContractRevision20261109 KnotHolonomy.ContractRevision20261110
open SourceEndpointContracts SourceActualCapAttachment SourceActualTwoCapGluing001 SourceOpenCollarGluing
open KnotHolonomy.ContractRevision20261020.PositiveWeightSupply
open KnotHolonomy.Unknotting.KnotType
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031045V2
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031050
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01CurrentLiteralQuotientCompactSeam
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01CurrentFixedClockSeamMap
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01CurrentFixedClockSeamHomeomorph
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01CurrentSourceCompactIntersectionLiteralCircles
attribute [local instance] quotientTopology
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Geometry d.disk)
local notation "T" => capAttachmentTimeOpen x d
local notation "X" => ActualTwoCapAttachment x d G
local notation "Y" => OriginalSigma x d G
local notation "U" => _root_.KnotHolonomy.Unknotting.KnotType.unknotRepresentative

/-- The current label insertion reverses the summands but not the angular labels. -/
theorem ct01_current_source_circle_labels_continuous :
    Continuous (ct01CurrentSourceCircleLabels x d) := by
  have hi : Continuous (fun θ : Circle => U θ) := (U).contMDiff.continuous
  have ho : Continuous (fun θ : Circle => d.representative θ) :=
    d.representative.isEmbedding.continuous
  have e : ct01CurrentSourceCircleLabels x d =
      Sum.elim (Sum.inr ∘ (fun θ : Circle => U θ))
        (Sum.inl ∘ (fun θ : Circle => d.representative θ)) := by
    funext s
    cases s <;> rfl
  rw [e]
  exact (continuous_inr.comp hi).sumElim (continuous_inl.comp ho)

/-- Different labels on one circle are different by the embedding of that
representative, and labels on distinct circles occupy distinct ambient summands. -/
theorem ct01_current_source_circle_labels_injective :
    Injective (ct01CurrentSourceCircleLabels x d) := by
  intro a b h
  cases a with
  | inl a =>
    cases b with
    | inl b =>
      change Sum.inr (U a) = Sum.inr (U b) at h
      exact congrArg Sum.inl ((U).isEmbedding.injective (Sum.inr.inj h))
    | inr b =>
      change Sum.inr (U a) = Sum.inl (d.representative b) at h
      cases h
  | inr a =>
    cases b with
    | inl b =>
      change Sum.inl (d.representative a) = Sum.inr (U b) at h
      cases h
    | inr b =>
      change Sum.inl (d.representative a) = Sum.inl (d.representative b) at h
      exact congrArg Sum.inr (d.representative.isEmbedding.injective (Sum.inl.inj h))

abbrev ct01PhysicalCompactIntersection (t : T) : Set Y :=
  (Subtype.val : Y → X) ⁻¹'
    (range (ct01CompactBothCapsInsertion x d G t) ∩
      range (ct01CompactRetainedInsertion x d G t))

/-- At every supplied common native clock, the physical intersection inherits
its topology from the actual quotient and is the disjoint union of the two
literal source circles. No older posted time is used. -/
def ct01_current_literal_source_circle_homeomorph (t : T) :
    (Circle ⊕ Circle) ≃ₜ ↥(ct01PhysicalCompactIntersection x d G t) := by
  let C := ct01PhysicalCompactIntersection x d G t
  letI : CompactSpace Circle := inferInstance
  letI : T2Space X := ct01_current_quotient_hausdorff x d G
  have eC : C = range (ct01CurrentPhysicalSourceCircles x d G t) :=
    ct01_actual_physical_compact_intersection_eq_literal_circles x d G t
  let f : (Circle ⊕ Circle) → ↥C := fun s =>
    ⟨ct01CurrentPhysicalSourceCircles x d G t s, eC.symm ▸ mem_range_self s⟩
  have contX : Continuous (ct01OriginalCompactSeam x d G t ∘ ct01CurrentSourceCircleLabels x d) :=
    (ct01_raw_compact_seam_cont x d G t).comp (ct01_current_source_circle_labels_continuous x d)
  have contY : Continuous (ct01CurrentPhysicalSourceCircles x d G t) :=
    contX.subtype_mk _
  have contF : Continuous f := contY.subtype_mk _
  have injF : Injective f := by
    intro a b h
    have hx := congrArg (fun q : ↥C => q.val.val) h
    apply ct01_current_source_circle_labels_injective x d
    apply ct01_raw_compact_seam_injective x d G t
    exact hx
  have surF : Surjective f := by
    intro q
    have hq : q.val ∈ range (ct01CurrentPhysicalSourceCircles x d G t) :=
      by
      rw [← eC]
      exact q.property
    obtain ⟨s, hs⟩ := hq
    exact ⟨s, Subtype.ext hs⟩
  let F := Equiv.ofBijective f ⟨injF, surF⟩
  let E := (contF.isClosedEmbedding injF).isEmbedding
  exact ⟨F, contF, E.isInducing.continuous_iff.mpr (by
    change Continuous (f ∘ F.symm)
    simpa only [show f ∘ F.symm = id from funext F.apply_symm_apply] using continuous_id)⟩

theorem ct01_current_literal_source_circle_homeomorph_readback (t : T) (s : Circle ⊕ Circle) :
    (ct01_current_literal_source_circle_homeomorph x d G t s).val.val =
      ct01OriginalCompactSeam x d G t (ct01CurrentSourceCircleLabels x d s) := rfl

#print axioms ct01_current_literal_source_circle_homeomorph
#print axioms ct01_current_literal_source_circle_homeomorph_readback
end KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01CurrentLiteralSourceCircleHomeomorph
