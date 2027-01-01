import CT01CurrentAmbientOverlapProjectionV4
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
open Set Function Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01CurrentAmbientOverlapInclusionsV4
open KnotHolonomy.FullContracts20261013 FloerObjects Completion
open KnotHolonomy.ContractRevision20261109 KnotHolonomy.ContractRevision20261110
open SourceEndpointContracts SourceActualCapAttachment SourceActualIncomingAttachment001
open SourceActualTwoCapGluing001 SourceOpenCollarGluing
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031045V2
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism (UnitS3)
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01CurrentActualAmbientOpenCover
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01CurrentLiteralQuotientCompactSeam
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01CurrentFixedClockSeamHomeomorph
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01CurrentLiteralAmbientOverlapV2
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01CurrentAmbientOverlapProjectionV4
attribute [local instance] quotientTopology
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Geometry d.disk)
local notation "e" => actualTwoCapOverlap x d G
local notation "X" => ActualTwoCapAttachment x d G


local notation "T" => capAttachmentTimeOpen x d
local notation "S" => (UnitS3 ⊕ UnitS3)
local notation "K" => (fun t : T => (range (ct01CompactBothCapsInsertion x d G t) ∩
  range (ct01CompactRetainedInsertion x d G t)))


local notation "Caps" => ambientCapsOpen x d G
local notation "Ret" => ambientRetainedOpen x d G

/-- Exact map of the *compact subset*, not a newly posted model, into
the CP1222 caps-side quotient range. -/
def ct01CurrentAmbientCompactSeamToCaps (t : T) : C(↥(K t),↥Caps) :=
  (ContinuousMap.inclusion (inter_subset_left : Caps ∩ Ret ⊆ Caps)).comp
    (ct01CurrentAmbientCompactSeamIntoOverlap x d G t)

/-- Exact map of the same compact subset into the CP1222 retained range. -/
def ct01CurrentAmbientCompactSeamToRetained (t : T) : C(↥(K t),↥Ret) :=
  (ContinuousMap.inclusion (inter_subset_right : Caps ∩ Ret ⊆ Ret)).comp
    (ct01CurrentAmbientCompactSeamIntoOverlap x d G t)

theorem ct01_current_ambient_compact_inclusions_readback (t : T) (p : ↥(K t)) :
    (ct01CurrentAmbientCompactSeamToCaps x d G t p).val = p.val ∧
    (ct01CurrentAmbientCompactSeamToRetained x d G t p).val = p.val :=
  ⟨ct01_current_ambient_compact_seam_inclusion_readback x d G t p,
    ct01_current_ambient_compact_seam_inclusion_readback x d G t p⟩

/-- The outgoing-left and incoming-right label positions stay identical
after passing through the true compact sphere intersection. The right-hand
coordinate is the original retained quotient representative, not a newly
chosen lift. -/
theorem ct01_current_ambient_compact_inclusions_original_posts (t : T) (s : S) :
    let p := ct01_actual_compact_seam_homeomorph x d G t s
    let q : actualTwoCapParameters x d :=
      Sum.map (fun θ => (θ,t)) (fun θ => (θ,t)) s
    (ct01CurrentAmbientCompactSeamToCaps x d G t p).val =
      leftInclusion e (actualTwoCapPoint x d q) ∧
    (ct01CurrentAmbientCompactSeamToRetained x d G t p).val =
      rightInclusion e (actualTwoCapOriginalPoint x d G q) := by
  let p := ct01_actual_compact_seam_homeomorph x d G t s
  let q : actualTwoCapParameters x d :=
    Sum.map (fun θ => (θ,t)) (fun θ => (θ,t)) s
  have hp : p.val = leftInclusion e (actualTwoCapPoint x d q) :=
    ct01_actual_compact_seam_homeomorph_readback x d G t s
  have hq : leftInclusion e (actualTwoCapPoint x d q) =
      rightInclusion e (actualTwoCapOriginalPoint x d G q) :=
    (left_right_eq_iff e _ _).mpr
      ⟨actualTwoCapOverlap_source x d G ▸ mem_range_self q,actualTwoCapOverlap_on x d G q⟩
  have h := ct01_current_ambient_compact_inclusions_readback x d G t p
  exact ⟨h.1.trans hp, h.2.trans (hp.trans hq)⟩

#print axioms ct01_current_ambient_compact_inclusions_readback
#print axioms ct01_current_ambient_compact_inclusions_original_posts
end KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01CurrentAmbientOverlapInclusionsV4
