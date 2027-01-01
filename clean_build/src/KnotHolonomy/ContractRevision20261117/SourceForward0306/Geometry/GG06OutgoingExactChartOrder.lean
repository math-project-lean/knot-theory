import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG06FaithfulChartGroup
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG06OriginalCapCyclicActionSlice
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG06OutgoingTrueE4Coordinates
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology Manifold
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG06
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 KnotHolonomy.ContractRevision20261110
open SourceEndpointContracts SourceActualSeifertCap SourceCapBranchedCarrier SourceCapBranchedTopology SourceCapFilledChartedSpace
open SourceCapFullDiskTransition SourceActualCapAttachment SourceActualTwoCapGluing001
open KnotHolonomy.ContractRevision20261114 SourceCapInteriorPositiveDeckHomeomorphism074 SourceCapFilledPositiveDeckHomeomorphism074
open KnotHolonomy.Geometry.SeifertRadialPushIn (ClosedBall4)
open GG06 GP02 SourceOpenCollarGluing
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
local notation "F" => capFilledPositiveDeck x d n
local notation "Y" => CapFilledCarrier x d n
local notation "I4" => 𝓡∂ 4
open GG07 ActualCapFilledPositiveDeckPeriod074
def outBranched (r : outgoingFullPiece x d n) := ∃ t, r.val = Sum.inr t
theorem outgoing_faithful (G : Completion.Geometry d.disk) (r : outgoingFullPiece x d n) :
    ∃ W : FaithfulWindow (outgoingSameXProj x d n G) r (outgoingE4Chart x d n hn r).source n,
      (outBranched x d n r → W.order=n) ∧ (¬outBranched x d n r → W.order=1) ∧
      (outBranched x d n r → ∀ a : ZMod n,∀ z,∃ g,W.action g z=routedSheet x d n a.val z) := by
  letI : NeZero n := ⟨hn.ne'⟩
  letI := SourceCapFilledHausdorff.capFilled_t2Space x d n
  letI := outgoingCyclicAction x d n hn
  apply faithfulWindow_exists (outgoingSameXProj x d n G) _ _ r _ (outgoingE4Chart x d n hn r).open_source
    (outgoingE4Chart_center x d n hn r) (outBranched x d n r)
  · intro h g
    obtain ⟨t,ht⟩ := h
    apply Subtype.ext
    change F^[g.toAdd.val] r.val=r.val
    rw [ht,samePiece_axis]
  · intro hb g eq
    rcases h : r.val with t|t
    · have e := congrArg Subtype.val eq
      change F^[g.toAdd.val] r.val=r.val at e
      rw [h] at e
      have ij := regularSheet_free x d n hn t ⟨g.toAdd.val,ZMod.val_lt _⟩ ⟨0,hn⟩ e
      apply Multiplicative.toAdd.injective
      apply ZMod.val_injective
      simpa using congrArg Fin.val ij
    · exact (hb ⟨t,h⟩).elim
  · intro g
    exact (((filledSheetHomeo x d n hn ⟨g.toAdd.val,ZMod.val_lt _⟩).continuous).comp continuous_subtype_val).subtype_mk _
  · intro a b; rw [outgoingSameX_fibres x d n hn]
    constructor
    · rintro ⟨k,hk,h⟩
      refine ⟨Multiplicative.ofAdd (k:ZMod n),Subtype.ext ?_⟩
      change F^[(k:ZMod n).val] a.val=b.val
      rwa [ZMod.val_natCast_of_lt hk]
    · rintro ⟨g,h⟩; exact ⟨g.toAdd.val,ZMod.val_lt _,congrArg Subtype.val h⟩
#print axioms outgoing_faithful
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG06
