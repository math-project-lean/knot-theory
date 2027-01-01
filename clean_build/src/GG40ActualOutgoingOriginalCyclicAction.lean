import GG40ActualOutgoingPositiveDeck
import P026GG28CapAssociatedReadback

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxRecDepth 4096
open Set Function Filter Topology
open scoped Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GG40OutgoingAuxiliary
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open SourceCapBranchedTopology SourceCapFilledHausdorff SourceCapFilledCompact SourceOpenCollarGluing
open SourceCapFullDiskTransition SourceActualCapPositiveDeck SourceCapFilledDeckPeriod SourceActualCapCyclicCover
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment
open Geometry.GG25Canonical Geometry.GG01
open P026GG28CyclicAssociated

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)

def actualOutgoingAuxiliaryAction : CyclicAction n (ActualOutgoingAuxiliaryNativeCap x d n hn) where
  act k z := (outgoingActualPositiveDeck x d n hn)^[k.val] z
  zero z := by simp only [ZMod.val_zero, Function.iterate_zero_apply]
  add k l z := by
    letI : NeZero n := ⟨hn.ne'⟩
    rw [ZMod.val_add]
    rw [(outgoingActualPositiveDeck_iterate_period x d n hn z).iterate_mod_apply]
    exact Function.iterate_add_apply _ _ _ _

theorem actualOutgoingAuxiliaryAction_natCast (j : ℕ) (z : ActualOutgoingAuxiliaryNativeCap x d n hn) :
    (actualOutgoingAuxiliaryAction x d n hn).act (j : ZMod n) z =
      (outgoingActualPositiveDeck x d n hn)^[j] z := by
  change (outgoingActualPositiveDeck x d n hn)^[(j : ZMod n).val] z = _
  rw [ZMod.val_natCast]
  exact (outgoingActualPositiveDeck_iterate_period x d n hn z).iterate_mod_apply j

theorem actualOutgoingAuxiliaryAction_one (z : ActualOutgoingAuxiliaryNativeCap x d n hn) :
    (actualOutgoingAuxiliaryAction x d n hn).act 1 z = outgoingActualPositiveDeck x d n hn z := by
  simpa only [Nat.cast_one,Function.iterate_one] using actualOutgoingAuxiliaryAction_natCast x d n hn 1 z

theorem actualOutgoingAuxiliaryAction_continuous (k : ZMod n) :
    Continuous ((actualOutgoingAuxiliaryAction x d n hn).act k) :=
  (outgoingActualPositiveDeck_continuous x d n hn).iterate k.val

theorem actualOutgoingAuxiliaryAction_closedCore (k : ZMod n) (a : CapFilledCarrier x d n) :
    (actualOutgoingAuxiliaryAction x d n hn).act k (actualOutgoingNativeClosedCoreMap x d n hn a) =
      actualOutgoingNativeClosedCoreMap x d n hn ((P026GG28CapAssociated.outgoingAction x d n hn).act k a) :=
  ((show Function.Semiconj (actualOutgoingNativeClosedCoreMap x d n hn)
      (capFilledPositiveDeck x d n) (outgoingActualPositiveDeck x d n hn)
    from fun p => (outgoingActualPositiveDeck_on_closedCore x d n hn p).symm).iterate_right k.val a).symm

theorem actualOutgoingAuxiliaryAction_left (k : ZMod n) (a : nativeAuxCapInterior x d n) :
    (actualOutgoingAuxiliaryAction x d n hn).act k
      (leftInclusion (outgoingActualNativeOverlap x d n hn) a) =
      leftInclusion (outgoingActualNativeOverlap x d n hn)
        ((outgoingActualPositiveDeckInterior x d n)^[k.val] a) :=
  ((show Function.Semiconj (leftInclusion (outgoingActualNativeOverlap x d n hn))
      (outgoingActualPositiveDeckInterior x d n) (outgoingActualPositiveDeck x d n hn)
    from fun p => (outgoingActualPositiveDeck_on_left x d n hn p).symm).iterate_right k.val a).symm

theorem actualOutgoingAuxiliaryAction_tail (k : ZMod n) (t : OriginalOutgoingNativeTail x d n) :
    (actualOutgoingAuxiliaryAction x d n hn).act k
      (rightInclusion (outgoingActualNativeOverlap x d n hn) t) =
      rightInclusion (outgoingActualNativeOverlap x d n hn)
        ((outgoingActualPositiveDeckTail x d n hn)^[k.val] t) :=
  ((show Function.Semiconj (rightInclusion (outgoingActualNativeOverlap x d n hn))
      (outgoingActualPositiveDeckTail x d n hn) (outgoingActualPositiveDeck x d n hn)
    from fun p => (outgoingActualPositiveDeck_on_tail x d n hn p).symm).iterate_right k.val t).symm

theorem actualOutgoingAuxiliaryAction_exact_period_on_original_regular
    (e : CapCyclicComplementCover x d n) (i j : ℕ) :
    (outgoingActualPositiveDeck x d n hn)^[i]
        (actualOutgoingNativeClosedCoreMap x d n hn (capCoverInclusion x d n e)) =
      (outgoingActualPositiveDeck x d n hn)^[j]
        (actualOutgoingNativeClosedCoreMap x d n hn (capCoverInclusion x d n e)) ↔
      (i : ZMod n) = (j : ZMod n) := by
  constructor
  · intro h
    apply P026GG28CapFreeness.outgoing_positive_iterate_unique x d n e i j
    apply (actualOutgoingNativeClosedCoreMap_isClosedEmbedding x d n hn).injective
    have he := (show Function.Semiconj (actualOutgoingNativeClosedCoreMap x d n hn)
        (capFilledPositiveDeck x d n) (outgoingActualPositiveDeck x d n hn)
      from fun p => (outgoingActualPositiveDeck_on_closedCore x d n hn p).symm)
    exact (he.iterate_right i _).trans (h.trans (he.iterate_right j _).symm)
  · intro h
    rw [← actualOutgoingAuxiliaryAction_natCast x d n hn i,
        ← actualOutgoingAuxiliaryAction_natCast x d n hn j,h]

theorem actualOutgoingAuxiliaryAction_original_regular_injective
    (e : CapCyclicComplementCover x d n) :
    Injective (fun k : ZMod n =>
      (actualOutgoingAuxiliaryAction x d n hn).act k
        (actualOutgoingNativeClosedCoreMap x d n hn (capCoverInclusion x d n e))) := by
  letI : NeZero n := ⟨hn.ne'⟩
  intro k l h
  simpa only [ZMod.natCast_zmod_val] using
    (actualOutgoingAuxiliaryAction_exact_period_on_original_regular x d n hn e k.val l.val).mp h

theorem actualOutgoingNativeCapLeg_originalDeckIterate (k : ℕ)
    (z : ActualOutgoingFilledSeam x d n) :
    (outgoingActualPositiveDeckInterior x d n)^[k] (outgoingActualNativeCapLeg x d n z) =
      outgoingActualNativeCapLeg x d n ((actualOutgoingFilledDeckHomeomorph x d n hn)^[k] z) := by
  symm
  apply (show Function.Semiconj (outgoingActualNativeCapLeg x d n)
    (actualOutgoingFilledDeckHomeomorph x d n hn) (outgoingActualPositiveDeckInterior x d n) from ?_).iterate_right
  intro p
  apply Subtype.ext
  rfl

section P012ActualNativeDeckCall

open Geometry.GG02.Outgoing809 Geometry.GG06.Rescue809
open Geometry.GG13 Geometry.GG17 Geometry.GG02.OriginalFrame809
open KnotHolonomy.Dots.Development.SingularAnalysis.CompatibleCover
open Geometry Geometry.GG02 Geometry.GG25Axis Geometry.GG14 Geometry.GG16 Geometry.GG24Overlap
open Geometry.GG21AdjointConjugation Geometry.GG21PhysicalCoefficient Geometry.GG26CanonicalFibre
open KnotHolonomy.ContractRevision20261020 NativeEndParameterGeometry PositiveWeightSupply
open KnotHolonomy.FullContracts20261013.ASDNormalConventions
open P012Original

universe u
variable {x d n}
  {S : ASDSetup.Raw.{u} d.disk n x.omega} [NeZero n]
  {hS : S.GeometryConditions} {hAb : AbelianBoundary S}
  {hPositive : PositiveNormalConvention S} {anchor : Circle}
  {D20 : GG20Data x d S anchor}
  {T : TruePhysicalFrameChart x d S hS hAb anchor}
  {g : ∀ _z : CapFilledCarrier x d n,E4 →L[ℝ] E4 →L[ℝ] ℝ} {β : ℝ}
  (Q : SelectedOutgoingGG25Match x d n S hS hAb hPositive anchor D20 T g β)
  (q₀ : axisBox T.a Q.radius)

theorem actualP012_outgoing_GLUE_native_action (w : GC03.Coord 4)
    (hw : w ∈ Q.nativeSeamTarget q₀) (k : ZMod n) :
    let h : 0<n := NeZero.pos n
    let z := Q.window.L (boxIncl Q.leWindow (Q.nativeSeamCapCoordinate q₀ w))
    let u' := outgoingActualNativeTailLeg x d n ((actualFullCollarHomeomorph x d n h).symm z)
    (Q.nativeSeamChart q₀ w = (outgoingActualNativeCapLeg x d n z).val) ∧
    (actualOutgoingAuxiliaryAction x d n h).act k
      (leftInclusion (outgoingActualNativeOverlap x d n h) (outgoingActualNativeCapLeg x d n z)) =
      leftInclusion (outgoingActualNativeOverlap x d n h)
        (outgoingActualNativeCapLeg x d n ((actualOutgoingFilledDeckHomeomorph x d n h)^[k.val] z)) ∧
    (actualOutgoingAuxiliaryAction x d n h).act k
      (leftInclusion (outgoingActualNativeOverlap x d n h) (outgoingActualNativeCapLeg x d n z)) =
      rightInclusion (outgoingActualNativeOverlap x d n h)
        ((outgoingActualPositiveDeckTail x d n h)^[k.val] u') ∧
    ((outgoingActualPositiveDeckTail x d n h)^[k.val] u').2=u'.2 := by
  dsimp only
  obtain ⟨hQ,hlegs⟩ := actualP012_outgoing_GLUE_native Q q₀ w hw
  refine ⟨hQ,?_,?_,(outgoingActualPositiveDeckTail_iterate_values x d n (NeZero.pos n) k.val _).2⟩
  · rw [actualOutgoingAuxiliaryAction_left,actualOutgoingNativeCapLeg_originalDeckIterate]
  · rw [hlegs,actualOutgoingAuxiliaryAction_tail]

end P012ActualNativeDeckCall
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GG40OutgoingAuxiliary

set_option pp.universes true
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.GG40OutgoingAuxiliary.actualOutgoingAuxiliaryAction
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.GG40OutgoingAuxiliary.actualOutgoingAuxiliaryAction_natCast
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.GG40OutgoingAuxiliary.actualOutgoingAuxiliaryAction_one
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.GG40OutgoingAuxiliary.actualOutgoingAuxiliaryAction_continuous
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.GG40OutgoingAuxiliary.actualOutgoingAuxiliaryAction_closedCore
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.GG40OutgoingAuxiliary.actualOutgoingAuxiliaryAction_left
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.GG40OutgoingAuxiliary.actualOutgoingAuxiliaryAction_tail
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.GG40OutgoingAuxiliary.actualOutgoingAuxiliaryAction_exact_period_on_original_regular
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.GG40OutgoingAuxiliary.actualOutgoingAuxiliaryAction_original_regular_injective
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.GG40OutgoingAuxiliary.actualOutgoingNativeCapLeg_originalDeckIterate
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.GG40OutgoingAuxiliary.actualP012_outgoing_GLUE_native_action
