import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG34
import P030GG35Schema

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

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

namespace Geometry.GG35

/-- The same preceding GG34 output is consumed by all real D28/D29 laws,
full native field operations, all-order seam jets, and the original E07/I01
compact SelfDual receiver. No physical-readback premise is added. -/
def actualData (D34 : GG34Data x d n S hS hAb anchor hn Q) :
    GG35Data x d n S hS hAb pos anchor hn Q hReduction D34 := by
  refine {
    laws := originalSelectedHodgeLaws x d n S hS hAb pos anchor hn Q hReduction
    arrow_jets := ?_
    deck_jets := ?_
    arrow_slot_jets := ?_
    deck_slot_jets := ?_
    arrow_slot_smooth := ?_
    deck_slot_smooth := ?_
    globalHodge_value := fun _ _ _ => rfl
    globalHodge_smooth := originalHodgeFamily_smooth x d n S hS hAb anchor hn Q
    globalHodge_deck := originalHodgeFamily_deck x d n S hS hAb pos anchor hn Q hReduction
    globalHodge_overlap := originalHodgeFamily_overlap x d n S hS hAb pos anchor hn Q hReduction
    hodgeCore_value := originalHodgeCore_value x d n S hS hAb pos anchor hn Q hReduction
    hodgeCore_involution := originalHodgeCore_involution x d n S hS hAb pos anchor hn Q hReduction
    e07SelfDual_value := originalE07SelfDual_value x d n S hS hAb pos anchor hn Q hReduction
    e07SelfDual_fixed_value := originalE07SelfDual_value_of_fixed x d n S hS hAb pos anchor hn Q hReduction }
  · intro a t
    exact originalHArrowSeamJets x d n S hS hAb pos anchor hn Q hReduction a t
  · intro i g t
    exact originalHDeckSeamJets x d n S hS hAb pos anchor hn Q hReduction i g t
  · intro a t w
    exact originalHArrowSeamSlotJets x d n S hS hAb pos anchor hn Q hReduction a t w
  · intro i g t w
    exact originalHDeckSeamSlotJets x d n S hS hAb pos anchor hn Q hReduction i g t w
  · intro a t ht w
    exact originalHArrowSeamSlotSmooth x d n S hS hAb pos anchor hn Q hReduction a t ht w
  · intro i g t ht w
    exact originalHDeckSeamSlotSmooth x d n S hS hAb pos anchor hn Q hReduction i g t ht w

end Geometry.GG35

namespace P030Original

/-- Joint original producer output; the second component consumes precisely
the first, with unchanged C0 and the original late hReduction. -/
def originalGG34GG35 :
    Σ' D34 : GG34Data x d n S hS hAb anchor hn Q,
      GG35Data x d n S hS hAb pos anchor hn Q hReduction D34 :=
  ⟨Geometry.GG34.actualData x d n S hS hAb anchor hn Q,
    Geometry.GG35.actualData x d n S hS hAb pos anchor hn Q hReduction
      (Geometry.GG34.actualData x d n S hS hAb anchor hn Q)⟩

/-- Material receiver on the actual original I01 compact two-form type. -/
def actualGG35E07Receiver (t : ActualNativeCores.TwoForm A F B R) :
    ActualNativeCores.SelfDual A F B R
      (originalGG34GG35 x d n S hS hAb pos anchor hn Q hReduction).1.hodge :=
  GG35Data.e07SelfDual x d n S hS hAb pos anchor hn Q hReduction
    (originalGG34GG35 x d n S hS hAb pos anchor hn Q hReduction).1
    (originalGG34GG35 x d n S hS hAb pos anchor hn Q hReduction).2 t

theorem actualGG35E07Receiver_value (t : ActualNativeCores.TwoForm A F B R)
    (i : (A).Chart) (z : (A).Model) :
    (actualGG35E07Receiver x d n S hS hAb pos anchor hn Q hReduction t).val.val i z =
      nativeSelfDualProjection A F
        (originalGG34GG35 x d n S hS hAb pos anchor hn Q hReduction).1.hodge i z (t.val i z) :=
  (originalGG34GG35 x d n S hS hAb pos anchor hn Q hReduction).2.e07SelfDual_value t i z

end P030Original
end KnotHolonomy.ContractRevision20261117.SourceForward0306
