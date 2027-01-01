import NativePacketOrdered
import NativePacketGerm
import P026WholeOriginal

/-! Compact-packet synthesis for the unchanged original same-Q P026 tensor
core.  Every locality and smoothness input of the internal gluing theorem is
proved here from the exact original atlas, family, and tensor package. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
open Set Function Filter
open scoped Topology ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P038NativePacketOriginal
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects ASDAdjoint ASDGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001
open ASDNormalConventions ASDCharacteristicNumbers
open P026OriginalContext GG28Construction P038NativePacket
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S) (pos : PositiveNormalConvention S)
  (anchor : Circle) (hn : 0 < n)
local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
local instance : T2Space (ActualTwoCapAttachment x d S.completion) :=
  actualTwoCapAttachment_t2Space x d S.completion
variable (Q : C0 x d n S hn anchor)
  (hReduction : ReductionEndCondition S.bundle S.normalReduction)
local notation "P" => P026Original.ofOriginal x d n S hS hAb pos anchor hn Q hReduction
local notation "A" => Q.D7.native
local notation "F" => selectedFibre x d n S hS hAb anchor hn Q.D7
local notation "B" => (P).D28.native

/-- The actual atlas's finite local deck relation, including every full axis. -/
theorem original_deckLocal : DeckLocal A := by
  intro i j a b z ha hb
  rcases a with ⟨a,has,hat⟩
  rcases b with ⟨b,hbs,hbt⟩
  subst i
  subst j
  have h := P026GG28ArrowLocality.selected_arrows_locally_target_deck x d n S hn Q.D7 a b
      hbs.symm hbt.symm z ha hb
  rw [hbt] at h
  exact h

/-- The actual coefficient transition is the very same original full-family
operator. Its germ law is read back through the original selected coordinates. -/
theorem original_colour_germ : GermLocal A F (colourTransport A F B) := by
  letI : NeZero n := ⟨Nat.ne_of_gt hn⟩
  rw [(P).D28.native_eq]
  intro i j a b z ha hb he
  let D := P026FullTransition.family Q.g Q.D5 hS hAb pos anchor hReduction
    (originalD20 x d n S anchor)
  have hE := P038NativePacketGerm.selected_transition_germ_eq Q.D7 D a.val b.val
    (a.source.trans b.source.symm) (a.target.trans b.target.symm) z ha hb he
  apply ContinuousLinearMap.ext
  intro v
  apply (selectedCoordinates x d n S hS hAb anchor hn Q.D7 j).injective
  simp only [Arrow.hom_apply,colourTransport]
  rw [selectedCoordinates_cast,selectedCoordinates_cast]
  simp only [ContinuousLinearEquiv.coe_coe]
  let MM := (P).D28.model
  have hreadA := MM.native_transition_read hS hAb a.val z (nativeFibreCast F a.source.symm v)
  have hreadB := MM.native_transition_read hS hAb b.val z (nativeFibreCast F b.source.symm v)
  calc
    _ = MM.transition a.val z (selectedCoordinates x d n S hS hAb anchor hn Q.D7 i v) := by
      simpa only [MM,selectedCoordinates_cast] using hreadA
    _ = MM.transition b.val z (selectedCoordinates x d n S hS hAb anchor hn Q.D7 i v) :=
      congrArg (fun e => e (selectedCoordinates x d n S hS hAb anchor hn Q.D7 i v)) hE
    _ = _ := by simpa only [MM,selectedCoordinates_cast] using hreadB.symm

theorem original_ordered_germ (q : ℕ) :
    GermLocal A (fun i => NativeOrdered 4 q (F i)) ((P).D29.tensor.ordered q).toNativeLinearTransport := by
  rw [(P).D29.tensor.ordered_prescribed q]
  exact ordered_germ_of_colour A F B
    (original_colour_germ x d n S hS hAb pos anchor hn Q hReduction) q

theorem original_ordered_overlap_smooth (q : ℕ) (a : (A).Arrow) :
    ContDiffOn ℝ ∞ (((P).D29.tensor.ordered q).overlap a) ((A).arrowDomain a) := by
  rw [(P).D29.tensor.ordered_prescribed q]
  exact ordered_overlap_smooth A F B q a

/-- A smooth, compact, actual-deck-equivariant full-chart packet extends to
the literal original ordered core; the own-chart function is unchanged. -/
theorem exists_original_ordered_core (q : ℕ) (i : (A).Chart) (K : Set E4)
    (hK : IsCompact K) (hKU : K ⊆ (A).domain i)
    (v : E4 → NativeOrdered 4 q (F i)) (hv : ContDiff ℝ ∞ v) (hs : tsupport v ⊆ K)
    (hDeck : ∀ g z, z ∈ (A).domain i →
      v ((A).deck i g z) = ((P).D29.tensor.ordered q).deck i g z (v z)) :
    ∃ u : NativeCompactCore.Core A (fun j => NativeOrdered 4 q (F j))
      ((P).D29.tensor.ordered q).toNativeLinearTransport,
      u.val i = v ∧ ∀ j z, z ∈ (A).domain j →
        (A).projection j z ∉ (A).projection i '' K → u.val j z = 0 :=
  exists_compactPacketCore A Q.D7.laws (fun j => NativeOrdered 4 q (F j))
    ((P).D29.tensor.ordered q).toNativeLinearTransport ((P).D29.tensor.ordered_laws q)
    (original_ordered_germ x d n S hS hAb pos anchor hn Q hReduction q)
    (original_deckLocal x d n S anchor hn Q)
    (original_ordered_overlap_smooth x d n S hS hAb pos anchor hn Q hReduction q)
    i K hK hKU v hv hs hDeck

#print axioms original_colour_germ
#print axioms exists_original_ordered_core
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P038NativePacketOriginal
