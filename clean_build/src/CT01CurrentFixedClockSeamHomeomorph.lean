import CT01CurrentFixedClockSeamMap
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
open Set Function Metric Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01CurrentFixedClockSeamHomeomorph
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects Completion
open KnotHolonomy.ContractRevision20261109 KnotHolonomy.ContractRevision20261110
open SourceEndpointContracts SourceActualCapAttachment SourceActualTwoCapGluing001 SourceOpenCollarGluing
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031045V2
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01CurrentLiteralQuotientCompactSeam
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01CurrentFixedClockSeamMap
attribute [local instance] quotientTopology
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Geometry d.disk)
local notation "T" => capAttachmentTimeOpen x d
local notation "e" => (actualTwoCapOverlap x d G)
local notation "X" => ActualTwoCapAttachment x d G
local notation "V4" => KnotHolonomy.Dots.SharedGeometry.E4

/-- The original closed-cross-graph Hausdorff theorem in the current
literal quotient topology, not a replacement topology on the carrier. -/
theorem ct01_current_quotient_hausdorff :
    @T2Space X (quotientTopology x d G) :=
  _root_.KnotHolonomy.ContractRevision20261110.SourceActualTwoCapGluing001.actualTwoCapAttachment_t2Space x d G

/-- Both actual closed compact seams are precisely their two S³ with the
given common native cap clock, using the literal inclusions into X. -/
def ct01_actual_compact_seam_homeomorph (t : T) :
    (UnitS3 ⊕ UnitS3) ≃ₜ
      ↥(range (ct01CompactBothCapsInsertion x d G t) ∩ range (ct01CompactRetainedInsertion x d G t)) := by
  let C := range (ct01CompactBothCapsInsertion x d G t) ∩
    range (ct01CompactRetainedInsertion x d G t)
  letI : CompactSpace UnitS3 :=
    isCompact_iff_compactSpace.mp (isCompact_sphere (0:V4) 1)
  letI : T2Space X := ct01_current_quotient_hausdorff x d G
  have eq : C = range (ct01OriginalCompactSeam x d G t) := ct01_actual_compact_intersection_eq_seam x d G t
  let f : (UnitS3 ⊕ UnitS3) → ↥C := fun p =>
    ⟨ct01OriginalCompactSeam x d G t p,eq.symm ▸ mem_range_self p⟩
  have continuousF : Continuous f := (ct01_raw_compact_seam_cont x d G t).subtype_mk _
  have inj : Injective f := fun a b h => ct01_raw_compact_seam_injective x d G t (congrArg Subtype.val h)
  have sur : Surjective f := by
    intro y
    have h : y.val ∈ range (ct01OriginalCompactSeam x d G t) := by
      rw [←eq]
      exact y.property
    obtain ⟨p,hp⟩ := h
    exact ⟨p,Subtype.ext hp⟩
  let F := Equiv.ofBijective f ⟨inj,sur⟩
  let E := (continuousF.isClosedEmbedding inj).isEmbedding
  exact ⟨F,continuousF,E.isInducing.continuous_iff.mpr (by
    change Continuous (f ∘ F.symm)
    simpa only [show f ∘ F.symm = id from funext F.apply_symm_apply] using continuous_id)⟩

theorem ct01_actual_compact_seam_homeomorph_readback (t : T) (p : UnitS3 ⊕ UnitS3) :
    (ct01_actual_compact_seam_homeomorph x d G t p).val =
    ct01OriginalCompactSeam x d G t p := rfl

#print axioms ct01_current_quotient_hausdorff
#print axioms ct01_actual_compact_seam_homeomorph
#print axioms ct01_actual_compact_seam_homeomorph_readback
end KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01CurrentFixedClockSeamHomeomorph
