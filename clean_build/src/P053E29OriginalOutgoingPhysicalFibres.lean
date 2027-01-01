import GG40ActualOutgoingNativeToPhysical
import P037OutgoingCapDeckReadback
import P026GG28CapAssociatedFibre
/-! Exact orbit fibres of the unchanged original outgoing physical
projection, including the axis and both pieces of the glued auxiliary cap.
Only the already verified original cap orbit law and original seam are used. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option maxRecDepth 8192
open Set Function Filter Topology
open scoped Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043OutgoingPhysical
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open SourceCapFullDiskTransition SourceOpenCollarGluing SourceCapProjectionMatchingNeighborhood
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment
open GG40OutgoingAuxiliary Geometry.GG40OutgoingAuxiliary Geometry.GG25Canonical
open Geometry.GG02 P037OutgoingCapDeck P026GG28CapAssociated

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
local notation "U" => nativeAuxCapInterior x d n
local notation "N" => ActualOutgoingAuxiliaryNativeCap x d n hn
local notation "P" => outgoingNativeToPhysical x d n hn
local notation "L" => leftInclusion (outgoingActualNativeOverlap x d n hn)
local notation "R" => rightInclusion (outgoingActualNativeOverlap x d n hn)
local notation "LP" => leftInclusion (outgoingAuxiliaryOverlap x d)
local notation "RP" => rightInclusion (outgoingAuxiliaryOverlap x d)
local notation "G" => actualOutgoingAuxiliaryAction x d n hn

theorem interior_iterate_val (r : ℕ) (a : U) :
    ((outgoingActualPositiveDeckInterior x d n)^[r] a).val =
      (capFilledPositiveDeck x d n)^[r] a.val :=
  (show Semiconj (Subtype.val : U → CapFilledCarrier x d n)
      (outgoingActualPositiveDeckInterior x d n) (capFilledPositiveDeck x d n)
    from fun _ => rfl).iterate_right r a

include hn in
theorem interior_fibres (a b : U) :
    outgoingNativeInteriorToPhysical x d n a=outgoingNativeInteriorToPhysical x d n b ↔
      ∃k : ZMod n, (outgoingActualPositiveDeckInterior x d n)^[k.val] a=b := by
  constructor
  · intro h
    have hb : capBranchedProjection x d n b.val=capBranchedProjection x d n a.val := by
      apply Subtype.ext
      exact (congrArg (fun z : capAttachmentBall x d => z.val) h).symm
    obtain ⟨k,hk⟩ := outgoingAction_fibre x d n hn a.val b.val hb
    refine ⟨k,Subtype.ext ?_⟩
    exact (interior_iterate_val x d n k.val a).trans hk
  · rintro ⟨k,rfl⟩
    apply Subtype.ext
    have he : capBranchedProjection x d n
        (((outgoingActualPositiveDeckInterior x d n)^[k.val]) a).val =
        capBranchedProjection x d n a.val := by
      rw [interior_iterate_val]
      exact originalFullCapProjection_iterate x d n a.val k.val
    exact congrArg (fun z : KnotHolonomy.Geometry.SeifertRadialPushIn.ClosedBall4 => z.val) he.symm

theorem boundary_iterate_values (r : ℕ) (a : originalFullBoundary x d n) :
    ((originalFullBoundaryDeck x d n hn)^[r] a).val.1=
        (capFilledPositiveDeck x d n)^[r] a.val.1 ∧
      ((originalFullBoundaryDeck x d n hn)^[r] a).val.2=a.val.2 := by
  constructor
  · exact (show Semiconj (fun q : originalFullBoundary x d n => q.val.1)
      (originalFullBoundaryDeck x d n hn) (capFilledPositiveDeck x d n)
      from fun _ => rfl).iterate_right r a
  · simpa using (show Semiconj (fun q : originalFullBoundary x d n => q.val.2)
      (originalFullBoundaryDeck x d n hn) id from fun _ => rfl).iterate_right r a

theorem boundary_fibres (a b : originalFullBoundary x d n) (h : a.val.2=b.val.2) :
    ∃k : ZMod n, (originalFullBoundaryDeck x d n hn)^[k.val] a=b := by
  have hp : capBranchedProjection x d n b.val.1=capBranchedProjection x d n a.val.1 := by
    apply Subtype.ext
    exact b.property.trans ((congrArg Subtype.val h).symm.trans a.property.symm)
  obtain ⟨k,hk⟩ := outgoingAction_fibre x d n hn a.val.1 b.val.1 hp
  refine ⟨k,Subtype.ext (Prod.ext ?_ ?_)⟩
  · exact (boundary_iterate_values x d n hn k.val a).1.trans hk
  · exact (boundary_iterate_values x d n hn k.val a).2.trans h

theorem tail_fibres (a b : OriginalOutgoingNativeTail x d n)
    (h : outgoingNativeTailToPhysical x d n a=outgoingNativeTailToPhysical x d n b) :
    ∃k : ZMod n, (outgoingActualPositiveDeckTail x d n hn)^[k.val] a=b := by
  have ht : a.2=b.2 := congrArg (fun q : OriginalOutgoingExtendedProduct x d => q.2) h
  have hb : a.1.val.2=b.1.val.2 := congrArg (fun q : OriginalOutgoingExtendedProduct x d => q.1) h
  obtain ⟨k,hk⟩ := boundary_fibres x d n hn a.1 b.1 hb
  refine ⟨k,Prod.ext ?_ ?_⟩
  · exact (outgoingActualPositiveDeckTail_iterate_values x d n hn k.val a).1.trans hk
  · exact (outgoingActualPositiveDeckTail_iterate_values x d n hn k.val a).2.trans ht

/-- A native point over the physical interior is itself represented in the
original native cap interior, including negative-clock overlap points. -/
theorem native_over_interior (z : N) (c : capAttachmentBall x d) (h : P z=LP c) :
    ∃a : U, L a=z ∧ outgoingNativeInteriorToPhysical x d n a=c := by
  obtain ⟨r,rfl⟩ := collarQuotient_surjective (outgoingActualNativeOverlap x d n hn) z
  cases r with
  | inl a =>
      change P (L a)=LP c at h
      rw [outgoingNativeToPhysical_on_left] at h
      exact ⟨a,rfl,(leftInclusion_isOpenEmbedding (outgoingAuxiliaryOverlap x d)).injective h⟩
  | inr t =>
      change P (R t)=LP c at h
      rw [outgoingNativeToPhysical_on_tail] at h
      obtain ⟨p,_,hp⟩ := (outgoingAuxiliary_left_right_iff x d c
        (outgoingNativeTailToPhysical x d n t)).mp h.symm
      have ht : t.2.val < 0 := by
        have he := congrArg (fun q : OriginalOutgoingExtendedProduct x d => q.2.val) hp
        change -p.2.val=t.2.val at he
        linarith [p.2.property.1]
      obtain ⟨q,hq⟩ := (show t∈range (outgoingActualNativeTailLeg x d n) from by
        rw [outgoingActualNativeTailLeg_range]
        exact ht)
      let a := outgoingOriginalBoundaryToNativeCap x d n hn q
      have he : L a=R t :=
        (outgoingActualNative_left_right_iff x d n hn a t).mpr ⟨q,rfl,hq⟩
      refine ⟨a,he,?_⟩
      apply (leftInclusion_isOpenEmbedding (outgoingAuxiliaryOverlap x d)).injective
      calc
        LP (outgoingNativeInteriorToPhysical x d n a) = P (L a) :=
          (outgoingNativeToPhysical_on_left x d n hn a).symm
        _ = P (R t) := congrArg P he
        _ = LP c := (outgoingNativeToPhysical_on_tail x d n hn t).trans h

theorem physical_fibres (p q : N) : P p=P q ↔ ∃k : ZMod n, (G).act k p=q := by
  constructor
  · intro h
    obtain ⟨r,rfl⟩ := collarQuotient_surjective (outgoingActualNativeOverlap x d n hn) p
    cases r with
    | inl a =>
        change ∃k : ZMod n,(G).act k (L a)=q
        obtain ⟨b,hb,hbase⟩ := native_over_interior x d n hn q
          (outgoingNativeInteriorToPhysical x d n a)
          (h.symm.trans (outgoingNativeToPhysical_on_left x d n hn a))
        obtain ⟨k,hk⟩ := (interior_fibres x d n hn a b).mp hbase.symm
        refine ⟨k,?_⟩
        rw [actualOutgoingAuxiliaryAction_left,hk,hb]
    | inr t =>
        obtain ⟨s,rfl⟩ := collarQuotient_surjective (outgoingActualNativeOverlap x d n hn) q
        cases s with
        | inl a =>
            change ∃k : ZMod n,(G).act k (R t)=L a
            obtain ⟨b,hb,hbase⟩ := native_over_interior x d n hn (R t)
              (outgoingNativeInteriorToPhysical x d n a)
              (h.trans (outgoingNativeToPhysical_on_left x d n hn a))
            obtain ⟨k,hk⟩ := (interior_fibres x d n hn b a).mp hbase
            refine ⟨k,?_⟩
            rw [←hb,actualOutgoingAuxiliaryAction_left,hk]
        | inr s =>
            change P (R t)=P (R s) at h
            rw [outgoingNativeToPhysical_on_tail,outgoingNativeToPhysical_on_tail] at h
            have hs := (rightInclusion_isOpenEmbedding (outgoingAuxiliaryOverlap x d)).injective h
            obtain ⟨k,hk⟩ := tail_fibres x d n hn t s hs
            exact ⟨k,(actualOutgoingAuxiliaryAction_tail x d n hn k t).trans (congrArg R hk)⟩
  · rintro ⟨k,rfl⟩
    exact (outgoingNativeToPhysical_cyclicAction x d n hn k p).symm

#print axioms interior_fibres
#print axioms tail_fibres
#print axioms physical_fibres
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043OutgoingPhysical
