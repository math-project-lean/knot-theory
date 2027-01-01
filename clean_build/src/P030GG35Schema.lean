import P030GG34Schema

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 200000

open Set Function MeasureTheory
open scoped Topology ContDiff BigOperators Matrix

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open KnotHolonomy.ContractRevision20261110.SourceActualTwoCapGluing001
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open ASDNormalConventions ASDCharacteristicNumbers
open P026OriginalContext GG28Construction NativeInvariantSmoothing P026Hodge P030ExactHodge

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S)
  (pos : PositiveNormalConvention S) (anchor : Circle) (hn : 0 < n)

local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
local instance : MeasurableSpace (ActualTwoCapAttachment x d S.completion) := borel _
local instance : BorelSpace (ActualTwoCapAttachment x d S.completion) := ⟨rfl⟩

variable (Q : C0 x d n S hn anchor)
  (hReduction : ReductionEndCondition S.bundle S.normalReduction)
local notation "P" => P026Original.ofOriginal x d n S hS hAb pos anchor hn Q hReduction
local notation "A" => Q.D7.native
local notation "F" => selectedFibre x d n S hS hAb anchor hn Q.D7
local notation "H" => originalSelectedHodge x d n S hS hAb anchor hn Q
local notation "e" => selectedBasis x d n S hn Q.D7
local notation "B" => (P).D28.native
local notation "R" => (P).D29.tensor.alternating 2
local notation "Family" => NativeCompactCore.RawFamily A
  (fun i => NativeAlternating (A).dimension 2 (F i))

def GG35Field_laws (D34 : GG34Data x d n S hS hAb anchor hn Q) :=
  NativeHodgeTwoLaws A F B R D34.hodge

def GG35Field_arrow_jets (D34 : GG34Data x d n S hS hAb anchor hn Q) :=
  ∀ (a : (A).Arrow)
    (t : (A).Model → NativeAlternating (A).dimension 2 (F ((A).sourceChart a))),
    OpenTransportJets ((A).arrowDomain a)
      (fun z => D34.hodge.star ((A).targetChart a) ((A).arrow a z)
        ((R).toNativeLinearTransport.overlap a z (t z)))
      (fun z => (R).toNativeLinearTransport.overlap a z
        (D34.hodge.star ((A).sourceChart a) z (t z)))

def GG35Field_deck_jets (D34 : GG34Data x d n S hS hAb anchor hn Q) :=
  ∀ (i : (A).Chart) (g : ZMod ((A).order i))
    (t : (A).Model → NativeAlternating (A).dimension 2 (F i)),
    OpenTransportJets ((A).domain i)
      (fun z => D34.hodge.star i ((A).deck i g z) ((R).toNativeLinearTransport.deck i g z (t z)))
      (fun z => (R).toNativeLinearTransport.deck i g z (D34.hodge.star i z (t z)))

def GG35Field_arrow_slot_jets (D34 : GG34Data x d n S hS hAb anchor hn Q) :=
  ∀ (a : (A).Arrow)
    (t : (A).Model → NativeAlternating (A).dimension 2 (F ((A).sourceChart a)))
    (w : Fin 2 → (A).Model),
    OpenTransportJets ((A).arrowDomain a)
      (fun z => D34.hodge.star ((A).targetChart a) ((A).arrow a z)
        ((R).toNativeLinearTransport.overlap a z (t z))
        (fun j => (A).derivative a z (w j)))
      (fun z => (B).transition a z (D34.hodge.star ((A).sourceChart a) z (t z) w))

def GG35Field_deck_slot_jets (D34 : GG34Data x d n S hS hAb anchor hn Q) :=
  ∀ (i : (A).Chart) (g : ZMod ((A).order i))
    (t : (A).Model → NativeAlternating (A).dimension 2 (F i)) (w : Fin 2 → (A).Model),
    OpenTransportJets ((A).domain i)
      (fun z => D34.hodge.star i ((A).deck i g z) ((R).toNativeLinearTransport.deck i g z (t z))
        (fun j => (A).deckDerivative i g z (w j)))
      (fun z => (B).deck i g (D34.hodge.star i z (t z) w))

def GG35Field_arrow_slot_smooth (D34 : GG34Data x d n S hS hAb anchor hn Q) :=
  ∀ (a : (A).Arrow)
    (t : (A).Model → NativeAlternating (A).dimension 2 (F ((A).sourceChart a))),
    ContDiffOn ℝ ∞ t ((A).domain ((A).sourceChart a)) →
    ∀ w : Fin 2 → (A).Model,
    ContDiffOn ℝ ∞ (fun z => D34.hodge.star ((A).targetChart a) ((A).arrow a z)
        ((R).toNativeLinearTransport.overlap a z (t z))
        (fun j => (A).derivative a z (w j))) ((A).arrowDomain a) ∧
    ContDiffOn ℝ ∞ (fun z => (B).transition a z
      (D34.hodge.star ((A).sourceChart a) z (t z) w)) ((A).arrowDomain a)

def GG35Field_deck_slot_smooth (D34 : GG34Data x d n S hS hAb anchor hn Q) :=
  ∀ (i : (A).Chart) (g : ZMod ((A).order i))
    (t : (A).Model → NativeAlternating (A).dimension 2 (F i)),
    ContDiffOn ℝ ∞ t ((A).domain i) → ∀ w : Fin 2 → (A).Model,
    ContDiffOn ℝ ∞ (fun z => D34.hodge.star i ((A).deck i g z)
        ((R).toNativeLinearTransport.deck i g z (t z))
        (fun j => (A).deckDerivative i g z (w j))) ((A).domain i) ∧
    ContDiffOn ℝ ∞ (fun z => (B).deck i g (D34.hodge.star i z (t z) w)) ((A).domain i)

def GG35Field_globalHodge_value (D34 : GG34Data x d n S hS hAb anchor hn Q)
    (globalHodge : Family → Family) :=
  ∀ t i z, globalHodge t i z = D34.hodge.star i z (t i z)

def GG35Field_globalHodge_smooth (D34 : GG34Data x d n S hS hAb anchor hn Q)
    (globalHodge : Family → Family) :=
  ∀ t, (∀ i, ContDiffOn ℝ ∞ (t i) ((A).domain i)) →
    ∀ i, ContDiffOn ℝ ∞ (globalHodge t i) ((A).domain i)

def GG35Field_globalHodge_deck (D34 : GG34Data x d n S hS hAb anchor hn Q)
    (globalHodge : Family → Family) :=
  ∀ t,
    (∀ i g z, z ∈ (A).domain i →
      t i ((A).deck i g z) = (R).toNativeLinearTransport.deck i g z (t i z)) →
    ∀ i g z, z ∈ (A).domain i →
      globalHodge t i ((A).deck i g z) =
        (R).toNativeLinearTransport.deck i g z (globalHodge t i z)

def GG35Field_globalHodge_overlap (D34 : GG34Data x d n S hS hAb anchor hn Q)
    (globalHodge : Family → Family) :=
  ∀ t,
    (∀ a z, z ∈ (A).arrowDomain a →
      t ((A).targetChart a) ((A).arrow a z) =
        (R).toNativeLinearTransport.overlap a z (t ((A).sourceChart a) z)) →
    ∀ a z, z ∈ (A).arrowDomain a →
      globalHodge t ((A).targetChart a) ((A).arrow a z) =
        (R).toNativeLinearTransport.overlap a z (globalHodge t ((A).sourceChart a) z)

def GG35Field_hodgeCore_value (D34 : GG34Data x d n S hS hAb anchor hn Q)
    (hodgeCore : ActualNativeCores.TwoForm A F B R → ActualNativeCores.TwoForm A F B R) :=
  ∀ t i z, (hodgeCore t).val i z = D34.hodge.star i z (t.val i z)

def GG35Field_hodgeCore_involution (D34 : GG34Data x d n S hS hAb anchor hn Q)
    (hodgeCore : ActualNativeCores.TwoForm A F B R → ActualNativeCores.TwoForm A F B R) :=
  ∀ t, hodgeCore (hodgeCore t) = t

def GG35Field_e07SelfDual_value (D34 : GG34Data x d n S hS hAb anchor hn Q)
    (e07SelfDual : ActualNativeCores.TwoForm A F B R → ActualNativeCores.SelfDual A F B R D34.hodge) :=
  ∀ t i z, (e07SelfDual t).val.val i z =
    nativeSelfDualProjection A F D34.hodge i z (t.val i z)

def GG35Field_e07SelfDual_fixed_value (D34 : GG34Data x d n S hS hAb anchor hn Q)
    (e07SelfDual : ActualNativeCores.TwoForm A F B R → ActualNativeCores.SelfDual A F B R D34.hodge) :=
  ∀ t i z, D34.hodge.star i z (t.val i z) = t.val i z →
    (e07SelfDual t).val.val i z = t.val i z

/-- Concrete fields of the two frozen GG35 registry clauses (C0306-034).
Every occurrence of Hodge below is the same preceding GG34 output. Actual
GG29 transport acts in both tangent slots; ordinary coarse-axis derivatives
never occur. The E07/I01 output is the literal original receiver type. -/
structure GG35Data (D34 : GG34Data x d n S hS hAb anchor hn Q) where
  laws : GG35Field_laws x d n S hS hAb pos anchor hn Q hReduction D34
  arrow_jets : GG35Field_arrow_jets x d n S hS hAb pos anchor hn Q hReduction D34
  deck_jets : GG35Field_deck_jets x d n S hS hAb pos anchor hn Q hReduction D34
  arrow_slot_jets : GG35Field_arrow_slot_jets x d n S hS hAb pos anchor hn Q hReduction D34
  deck_slot_jets : GG35Field_deck_slot_jets x d n S hS hAb pos anchor hn Q hReduction D34
  arrow_slot_smooth : GG35Field_arrow_slot_smooth x d n S hS hAb pos anchor hn Q hReduction D34
  deck_slot_smooth : GG35Field_deck_slot_smooth x d n S hS hAb pos anchor hn Q hReduction D34
  globalHodge_value : GG35Field_globalHodge_value x d n S hS hAb anchor hn Q D34 (originalHodgeFamily x d n S hS hAb anchor hn Q)
  globalHodge_smooth : GG35Field_globalHodge_smooth x d n S hS hAb anchor hn Q D34 (originalHodgeFamily x d n S hS hAb anchor hn Q)
  globalHodge_deck : GG35Field_globalHodge_deck x d n S hS hAb pos anchor hn Q hReduction D34 (originalHodgeFamily x d n S hS hAb anchor hn Q)
  globalHodge_overlap : GG35Field_globalHodge_overlap x d n S hS hAb pos anchor hn Q hReduction D34 (originalHodgeFamily x d n S hS hAb anchor hn Q)
  hodgeCore_value : GG35Field_hodgeCore_value x d n S hS hAb pos anchor hn Q hReduction D34 (originalHodgeCore x d n S hS hAb pos anchor hn Q hReduction)
  hodgeCore_involution : GG35Field_hodgeCore_involution x d n S hS hAb pos anchor hn Q hReduction D34 (originalHodgeCore x d n S hS hAb pos anchor hn Q hReduction)
  e07SelfDual_value : GG35Field_e07SelfDual_value x d n S hS hAb pos anchor hn Q hReduction D34 (originalE07SelfDual x d n S hS hAb pos anchor hn Q hReduction)
  e07SelfDual_fixed_value : GG35Field_e07SelfDual_fixed_value x d n S hS hAb pos anchor hn Q hReduction D34 (originalE07SelfDual x d n S hS hAb pos anchor hn Q hReduction)

namespace GG35Data

variable (D34 : GG34Data x d n S hS hAb anchor hn Q)

def globalHodge (_D35 : GG35Data x d n S hS hAb pos anchor hn Q hReduction D34) :
    Family → Family := originalHodgeFamily x d n S hS hAb anchor hn Q

def hodgeCore (_D35 : GG35Data x d n S hS hAb pos anchor hn Q hReduction D34) :
    ActualNativeCores.TwoForm A F B R → ActualNativeCores.TwoForm A F B R :=
  originalHodgeCore x d n S hS hAb pos anchor hn Q hReduction

def e07SelfDual (_D35 : GG35Data x d n S hS hAb pos anchor hn Q hReduction D34) :
    ActualNativeCores.TwoForm A F B R → ActualNativeCores.SelfDual A F B R D34.hodge :=
  originalE07SelfDual x d n S hS hAb pos anchor hn Q hReduction

end GG35Data

end KnotHolonomy.ContractRevision20261117.SourceForward0306
