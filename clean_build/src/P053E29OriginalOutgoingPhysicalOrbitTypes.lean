import P053E29OriginalOutgoingPhysicalFibres
/-! The preserved outgoing cyclic cover has exactly the original full
branch isotropy and free regular orbits. The same facts hold on its actual
glued tail because the native boundary and the signed time are unchanged. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option maxRecDepth 8192
open Set Function Topology
open scoped Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043OutgoingPhysical
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open SourceCapFullDiskTransition SourceOpenCollarGluing SourceActualCapCyclicCover
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment
open GG40OutgoingAuxiliary Geometry.GG40OutgoingAuxiliary Geometry.GG25Canonical

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n) [NeZero n]
local notation "N" => ActualOutgoingAuxiliaryNativeCap x d n hn
local notation "G" => actualOutgoingAuxiliaryAction x d n hn
local notation "L" => leftInclusion (outgoingActualNativeOverlap x d n hn)
local notation "R" => rightInclusion (outgoingActualNativeOverlap x d n hn)

theorem interior_orbit_type (a : nativeAuxCapInterior x d n) :
    (∀k : ZMod n,(G).act k (L a)=L a) ∨ Injective (fun k : ZMod n => (G).act k (L a)) := by
  classical
  rcases a with ⟨a,ha⟩
  cases a with
  | inl e =>
      right
      have hae : capCoverInclusion x d n e ∈ nativeAuxCapInterior x d n := ha
      have he : actualOutgoingNativeClosedCoreMap x d n hn (capCoverInclusion x d n e)=
          L ⟨capCoverInclusion x d n e,hae⟩ := by
        unfold actualOutgoingNativeClosedCoreMap
        rw [dif_pos hae]
      change Injective (fun k : ZMod n => (G).act k (L ⟨capCoverInclusion x d n e,hae⟩))
      rw [←he]
      exact actualOutgoingAuxiliaryAction_original_regular_injective x d n hn e
  | inr b =>
      left
      intro k
      rw [actualOutgoingAuxiliaryAction_left]
      apply congrArg L
      apply Subtype.ext
      rw [interior_iterate_val]
      exact (show IsFixedPt (capFilledPositiveDeck x d n) (Sum.inr b) from rfl).iterate k.val

theorem boundary_orbit_type (y : originalFullBoundary x d n) :
    (∀k : ZMod n,(originalFullBoundaryDeck x d n hn)^[k.val] y=y) ∨
      Injective (fun k : ZMod n => (originalFullBoundaryDeck x d n hn)^[k.val] y) := by
  classical
  rcases y with ⟨⟨a,b⟩,hy⟩
  cases a with
  | inl e =>
      right
      intro k l he
      have h := congrArg (fun z : originalFullBoundary x d n => z.val.1) he
      rw [(boundary_iterate_values x d n hn k.val ⟨(Sum.inl e,b),hy⟩).1,
        (boundary_iterate_values x d n hn l.val ⟨(Sum.inl e,b),hy⟩).1] at h
      have hk := P026GG28CapFreeness.outgoing_positive_iterate_unique x d n e k.val l.val h
      simpa only [ZMod.natCast_zmod_val] using hk
  | inr a =>
      left
      intro k
      apply Subtype.ext
      apply Prod.ext
      · exact (boundary_iterate_values x d n hn k.val ⟨(Sum.inr a,b),hy⟩).1.trans
          ((show IsFixedPt (capFilledPositiveDeck x d n) (Sum.inr a) from rfl).iterate k.val)
      · exact (boundary_iterate_values x d n hn k.val ⟨(Sum.inr a,b),hy⟩).2

theorem tail_orbit_type (t : OriginalOutgoingNativeTail x d n) :
    (∀k : ZMod n,(G).act k (R t)=R t) ∨ Injective (fun k : ZMod n => (G).act k (R t)) := by
  rcases boundary_orbit_type x d n hn t.1 with hf|hf
  · left
    intro k
    rw [actualOutgoingAuxiliaryAction_tail]
    apply congrArg R
    apply Prod.ext
    · exact (outgoingActualPositiveDeckTail_iterate_values x d n hn k.val t).1.trans (hf k)
    · exact (outgoingActualPositiveDeckTail_iterate_values x d n hn k.val t).2
  · right
    intro k l h
    change (G).act k (R t)=(G).act l (R t) at h
    rw [actualOutgoingAuxiliaryAction_tail,actualOutgoingAuxiliaryAction_tail] at h
    have he := (rightInclusion_isOpenEmbedding (outgoingActualNativeOverlap x d n hn)).injective h
    apply hf
    exact (outgoingActualPositiveDeckTail_iterate_values x d n hn k.val t).1.symm.trans
      ((congrArg Prod.fst he).trans (outgoingActualPositiveDeckTail_iterate_values x d n hn l.val t).1)

theorem orbit_type (p : N) :
    (∀k : ZMod n,(G).act k p=p) ∨ Injective (fun k : ZMod n => (G).act k p) := by
  obtain ⟨r,rfl⟩ := collarQuotient_surjective (outgoingActualNativeOverlap x d n hn) p
  cases r with
  | inl a => exact interior_orbit_type x d n hn a
  | inr t => exact tail_orbit_type x d n hn t

#print axioms orbit_type
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043OutgoingPhysical
