import GG40ActualOutgoingClosedRadialLiftSelection

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
open Set Function Topology
open scoped Topology

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GG40OutgoingAuxiliary
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open SourceCapBranchedTopology SourceOpenCollarGluing
open SourceActualCapSphereCoordinates SourceActualCapInteriorCollar
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment
open Geometry.GG25Canonical Geometry.GG01

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (β : ℝ) (hβ : β ≤ capAttachmentWidth x d)

abbrev OriginalGG40RawWindow :=
  originalFullBoundary x d n × Ioo (0 : ℝ) β

/-- Positive raw time is the original clock, not a rescaling or sheet choice. -/
def actualGG40PositiveWindowOld (z : OriginalGG40RawWindow x d n β) :
    boundaryCylinder x d n :=
  (z.1,⟨z.2.val,z.2.property.1,z.2.property.2.trans_le hβ⟩)

def actualGG40PositiveWindowClosed (z : OriginalGG40RawWindow x d n β) :
    OriginalClosedNativeBoundaryBand x d n :=
  (z.1,⟨z.2.val,z.2.property.1.le,(z.2.property.2.trans_le hβ).le⟩)

/-- The map on the full native outgoing sheet is the exact CP004B F. -/
def actualGG40PositiveWindowCap (z : OriginalGG40RawWindow x d n β) :
    CapFilledCarrier x d n :=
  originalClosedNativeCapFamily x d n (actualGG40PositiveWindowClosed x d n β hβ z)

/-- Canonical old overlap, at the literal signed clock t = -s. -/
def actualGG40NegativeWindowPoint (hn : 0 < n)
    (z : OriginalGG40RawWindow x d n β) : ActualOutgoingAuxiliaryNativeCap x d n hn :=
  rightInclusion (outgoingActualNativeOverlap x d n hn)
    (outgoingActualNativeTailLeg x d n (actualGG40PositiveWindowOld x d n β hβ z))

/-- Exact pointwise consumer for a real P015 radial path. It uses its positive
projected cap flow and native zero endpoint, not a guessed deck label. CP009C
supplies the all-point endpoint uniqueness, including filled branch points. -/
theorem actualGG40PositiveWindowCap_eq_of_literalBoundaryPath
    (z : OriginalGG40RawWindow x d n β)
    (A : C(unitInterval,CapFilledCarrier x d n))
    (hA0 : A (0:unitInterval) = z.1.val.1)
    (hAπ : ∀ u : unitInterval, u ≠ 0 →
      (capBranchedProjection x d n (A u)).val =
        capSphereTimeMap x d (z.1.val.2,(u:ℝ)*z.2.val)) :
    A (1:unitInterval) = actualGG40PositiveWindowCap x d n β hβ z := by
  let s : OriginalClosedCapTime x d := (actualGG40PositiveWindowClosed x d n β hβ z).2
  change A (1:unitInterval) = originalClosedNativeCapFamily x d n (z.1,s)
  apply originalClosedNativeRadialLift_terminal_eq x d n z.1 s A hA0
  intro u
  apply Subtype.ext
  change (capBranchedProjection x d n (A u)).val =
    capSphereTimeMap x d (z.1.val.2,(u:ℝ)*z.2.val)
  by_cases h : u = 0
  · subst u
    change (capBranchedProjection x d n (A (0:unitInterval))).val =
      capSphereTimeMap x d (z.1.val.2,(0:ℝ)*z.2.val)
    rw [hA0,zero_mul,originalCapSphereFlow_zero]
    exact z.1.property
  · exact hAπ u h

theorem actualGG40PositiveWindowCap_same_old (hn : 0 < n)
    (z : OriginalGG40RawWindow x d n β) :
    actualGG40PositiveWindowCap x d n β hβ z =
      (outgoingOriginalBoundaryToNativeCap x d n hn
        (actualGG40PositiveWindowOld x d n β hβ z)).val := by
  exact originalClosedNativeCapFamily_same_original x d n hn
    (actualGG40PositiveWindowClosed x d n β hβ z) z.2.property.1
    (z.2.property.2.trans_le hβ)

/-- The actual signed range lies in the old C summand, at the exact cap point. -/
theorem actualGG40ClosedCore_on_negative_window (hn : 0 < n)
    (z : OriginalGG40RawWindow x d n β) :
    actualOutgoingNativeClosedCoreMap x d n hn
        (actualGG40PositiveWindowCap x d n β hβ z) =
      actualGG40NegativeWindowPoint x d n β hβ hn z := by
  let p := actualGG40PositiveWindowOld x d n β hβ z
  rw [actualGG40PositiveWindowCap_same_old x d n β hβ hn z]
  classical
  unfold actualOutgoingNativeClosedCoreMap
  rw [dif_pos (outgoingOriginalBoundaryToNativeCap x d n hn p).property]
  exact (outgoingActualNative_left_right_iff x d n hn _ _).mpr ⟨p,rfl,rfl⟩

/-- No other original core points contribute to the negative window. -/
theorem actualGG40NegativeWindow_core_preimage (hn : 0 < n) :
    (actualOutgoingNativeClosedCoreMap x d n hn) ⁻¹'
      range (actualGG40NegativeWindowPoint x d n β hβ hn) =
    range (actualGG40PositiveWindowCap x d n β hβ) := by
  ext a
  constructor
  · rintro ⟨z,hz⟩
    refine ⟨z,(actualOutgoingNativeClosedCoreMap_injective x d n hn) ?_⟩
    exact (actualGG40ClosedCore_on_negative_window x d n β hβ hn z).trans hz
  · rintro ⟨z,rfl⟩
    exact ⟨z,(actualGG40ClosedCore_on_negative_window x d n β hβ hn z).symm⟩

/-- No outward product mass contributes to the strictly negative window. -/
theorem actualGG40NegativeWindow_tail_preimage (hn : 0 < n) :
    (actualOutgoingNativeClosedTailMap x d n hn) ⁻¹'
      range (actualGG40NegativeWindowPoint x d n β hβ hn) = ∅ := by
  ext t
  constructor
  · rintro ⟨z,hz⟩
    change rightInclusion (outgoingActualNativeOverlap x d n hn)
      (outgoingActualNativeTailLeg x d n (actualGG40PositiveWindowOld x d n β hβ z)) =
      rightInclusion (outgoingActualNativeOverlap x d n hn)
        (outgoingClosedTailInclusion x d n t) at hz
    have ht := congrArg (fun p : OriginalOutgoingNativeTail x d n => p.2.val)
      ((rightInclusion_isOpenEmbedding (outgoingActualNativeOverlap x d n hn)).injective hz)
    change -z.2.val = t.2.val at ht
    have htneg : t.2.val < 0 := by
      rw [← ht]
      exact neg_lt_zero.mpr z.2.property.1
    exact False.elim ((not_lt_of_ge t.2.property) htneg)
  · intro ht
    exact False.elim ht

/-- This is exactly the right-chart image of (-β,0), not a narrower trim. -/
theorem actualGG40NegativeWindow_range (hn : 0 < n) :
    range (actualGG40NegativeWindowPoint x d n β hβ hn) =
      rightInclusion (outgoingActualNativeOverlap x d n hn) ''
        {t : OriginalOutgoingNativeTail x d n | t.2.val ∈ Ioo (-β) 0} := by
  ext p
  constructor
  · rintro ⟨z,rfl⟩
    exact ⟨outgoingActualNativeTailLeg x d n (actualGG40PositiveWindowOld x d n β hβ z),
      ⟨neg_lt_neg z.2.property.2,neg_lt_zero.mpr z.2.property.1⟩,rfl⟩
  · rintro ⟨t,ht,rfl⟩
    have ht₁ : -β < t.2.val := ht.1
    have ht₂ : t.2.val < 0 := ht.2
    let z : OriginalGG40RawWindow x d n β :=
      (t.1,⟨-t.2.val,neg_pos.mpr ht₂,by linarith only [ht₁]⟩)
    have h : outgoingActualNativeTailLeg x d n (actualGG40PositiveWindowOld x d n β hβ z) =
        t := Prod.ext rfl (Subtype.ext (neg_neg t.2.val))
    exact ⟨z,congrArg (rightInclusion (outgoingActualNativeOverlap x d n hn)) h⟩

set_option pp.universes true
#print axioms actualGG40PositiveWindowCap_eq_of_literalBoundaryPath
#print axioms actualGG40PositiveWindowCap_same_old
#print axioms actualGG40ClosedCore_on_negative_window
#print axioms actualGG40NegativeWindow_core_preimage
#print axioms actualGG40NegativeWindow_tail_preimage
#print axioms actualGG40NegativeWindow_range
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GG40OutgoingAuxiliary
