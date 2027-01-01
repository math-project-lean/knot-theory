import CT01CurrentOutgoingClosedMembership
noncomputable section
set_option autoImplicit false
set_option warningAsError true
open Set Function Topology
open scoped unitInterval
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01OutgoingFixedClockCapAvoidance
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects Completion
open KnotHolonomy.ContractRevision20261109 KnotHolonomy.ContractRevision20261110
open SourceEndpointContracts SourceActualCapAttachment SourceActualTwoCapGluing001 SourceOpenCollarGluing
open KnotHolonomy.Unknotting.KnotType
open GP031045V2 GP031048 GP031049 GP031050 GP031055
open SourceTruncatedCollarGluing SourceActualIncomingAttachment001
open CT01CurrentOutgoingPhysicalProductCollar CT01CurrentOutgoingClosedMembership
open CT01CurrentSurfaceCompactCoverPullback CT01CurrentLiteralSourceCircleHomeomorph
attribute [local instance] quotientTopology
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Geometry d.disk)
local notation "T" => capAttachmentTimeOpen x d
local notation "Y" => OriginalSigma x d G

/-- The exact outgoing 2D cap domain whose physical posting is on the
compact side of the original cut, not the whole outgoing open patch. -/
def outgoingAtCutCapDomain (t : T) : Set (outgoingParameterOpen x d) :=
  pushedOutgoingToFull x d G ⁻¹' ct01SourceCapsCompact x d G t

/-- The outgoing strict lower-clock point is in the full outgoing overlap
but outside the actual compact caps of the same cut. Hence the full outgoing
map cannot be removed as an everywhere-avoiding cap at this point. -/
theorem outgoingStrictLower_fullVsCutCap (θ : Circle) (c t : T) (hc : c.val < t.val) :
    let q := ct01CurrentOutgoingPhysicalProduct x d G (θ,c)
    (∃ y : outgoingParameterOpen x d, pushedOutgoingToFull x d G y = q) ∧
      q ∉ ct01SourceCapsCompact x d G t ∧
      (∀ y : physicalIncomingDisk, incomingDiskInDivisor x d G y ≠ q) ∧
      (∀ y : outgoingAtCutCapDomain x d G t, pushedOutgoingToFull x d G y.val ≠ q) := by
  let u := (ct01_current_outgoing_physical_collar_model x d G (θ,c)).val
  let q := ct01CurrentOutgoingPhysicalProduct x d G (θ,c)
  have hNot : q ∉ ct01SourceCapsCompact x d G t := by
    intro h
    exact (not_le_of_gt hc)
      ((ct01_current_outgoing_product_closed_membership x d G t (θ,c)).1.mp h)
  refine ⟨⟨u,rfl⟩,hNot,?_,?_⟩
  · intro i h
    exact caps_disjoint_on_sigma x d G u i h.symm
  · intro y h
    have hy : pushedOutgoingToFull x d G y.val ∈ ct01SourceCapsCompact x d G t := y.property
    rw [h] at hy
    exact hNot hy

/-- The exact outgoing seam remains on this physical compact cap. Its
pointwise posting is the actual original Sum.inr circle at the same t. -/
def outgoingAtCutCapSeam (t : T) : C(Circle,outgoingAtCutCapDomain x d G t) :=
  ⟨fun θ => ⟨(ct01_current_outgoing_physical_collar_model x d G (θ,t)).val,
      (ct01_current_outgoing_product_closed_membership x d G t (θ,t)).1.mpr le_rfl⟩,
    (continuous_subtype_val.comp
      ((ct01_current_outgoing_physical_collar_model x d G).continuous.comp
        (continuous_id.prodMk continuous_const))).subtype_mk _⟩

theorem outgoingAtCutCapSeam_physical (t : T) (θ : Circle) :
    pushedOutgoingToFull x d G (outgoingAtCutCapSeam x d G t θ).val =
      (ct01_current_literal_source_circle_homeomorph x d G t (Sum.inr θ)).val :=
  ct01_current_outgoing_physical_product_slice x d G t θ

theorem outgoingAtCutCapDomain_collar_iff (θ : Circle) (a t : T) :
    (ct01_current_outgoing_physical_collar_model x d G (θ,a)).val ∈
      outgoingAtCutCapDomain x d G t ↔ t.val ≤ a.val :=
  (ct01_current_outgoing_product_closed_membership x d G t (θ,a)).1

#print axioms outgoingStrictLower_fullVsCutCap
#print axioms outgoingAtCutCapSeam_physical
#print axioms outgoingAtCutCapDomain_collar_iff
end KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01OutgoingFixedClockCapAvoidance
