import P030ExactHodgeFrameAndProjectors
import P030ExactSelectedHodgeSeamJets

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

open Set Function MeasureTheory
open scoped Topology ContDiff

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P030ExactHodge
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open KnotHolonomy.ContractRevision20261110.SourceActualTwoCapGluing001
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open ASDNormalConventions ASDCharacteristicNumbers
open P026OriginalContext GG28Construction NativeInvariantSmoothing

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
local notation "HL" => originalSelectedHodgeLaws x d n S hS hAb pos anchor hn Q hReduction
local notation "B" => (P).D28.native
local notation "R" => (P).D29.tensor.alternating 2

/-- The Hodge field operation on the exact full native raw-family space.
No support or regular-locus restriction occurs in this definition. -/
def originalHodgeFamily
    (t : NativeCompactCore.RawFamily A (fun i => NativeAlternating (A).dimension 2 (F i))) :
    NativeCompactCore.RawFamily A (fun i => NativeAlternating (A).dimension 2 (F i)) :=
  fun i z => (H).star i z (t i z)

theorem originalHodgeFamily_smooth
    (t : NativeCompactCore.RawFamily A (fun i => NativeAlternating (A).dimension 2 (F i)))
    (ht : ∀ i, ContDiffOn ℝ ∞ (t i) ((A).domain i)) (i : (A).Chart) :
    ContDiffOn ℝ ∞ (originalHodgeFamily x d n S hS hAb anchor hn Q t i) ((A).domain i) :=
  ((H).smooth i).clm_apply (ht i)

theorem originalHodgeFamily_deck
    (t : NativeCompactCore.RawFamily A (fun i => NativeAlternating (A).dimension 2 (F i)))
    (ht : ∀ i g z, z ∈ (A).domain i →
      t i ((A).deck i g z) = (R).toNativeLinearTransport.deck i g z (t i z))
    (i : (A).Chart) (g : ZMod ((A).order i)) (z : (A).Model) (hz : z ∈ (A).domain i) :
    originalHodgeFamily x d n S hS hAb anchor hn Q t i ((A).deck i g z) =
      (R).toNativeLinearTransport.deck i g z
        (originalHodgeFamily x d n S hS hAb anchor hn Q t i z) := by
  unfold originalHodgeFamily
  rw [ht i g z hz]
  exact (HL).deck i g z hz (t i z)

theorem originalHodgeFamily_overlap
    (t : NativeCompactCore.RawFamily A (fun i => NativeAlternating (A).dimension 2 (F i)))
    (ht : ∀ a z, z ∈ (A).arrowDomain a →
      t ((A).targetChart a) ((A).arrow a z) =
        (R).toNativeLinearTransport.overlap a z (t ((A).sourceChart a) z))
    (a : (A).Arrow) (z : (A).Model) (hz : z ∈ (A).arrowDomain a) :
    originalHodgeFamily x d n S hS hAb anchor hn Q t
        ((A).targetChart a) ((A).arrow a z) =
      (R).toNativeLinearTransport.overlap a z
        (originalHodgeFamily x d n S hS hAb anchor hn Q t ((A).sourceChart a) z) := by
  unfold originalHodgeFamily
  rw [ht a z hz]
  exact (HL).overlap a z hz (t ((A).sourceChart a) z)

/-- The exact full-native Hodge operation also preserves the original I01
compact smooth two-form core, using its genuine support and compatibility. -/
def originalHodgeCore (t : ActualNativeCores.TwoForm A F B R) :
    ActualNativeCores.TwoForm A F B R := by
  let s : NativeCompactCore.RawFamily A (fun i => NativeAlternating (A).dimension 2 (F i)) :=
    originalHodgeFamily x d n S hS hAb anchor hn Q t.val
  refine ⟨s, ?_, ?_, ?_, ?_⟩
  · intro i
    exact originalHodgeFamily_smooth x d n S hS hAb anchor hn Q t.val
      (NativeCompactCore.core_smooth t) i
  · constructor
    · intro i g z hz
      exact originalHodgeFamily_deck x d n S hS hAb pos anchor hn Q hReduction
        t.val (NativeCompactCore.core_compatible t).1 i g z hz
    · intro a z hz
      exact originalHodgeFamily_overlap x d n S hS hAb pos anchor hn Q hReduction
        t.val (NativeCompactCore.core_compatible t).2 a z hz
  · obtain ⟨K, hK, htK⟩ := NativeCompactCore.core_compactlySupported t
    refine ⟨K, hK, ?_⟩
    intro i z hz hp
    change (H).star i z (t.val i z) = 0
    rw [htK i z hz hp, map_zero]
  · intro i z hz
    change (H).star i z (t.val i z) = 0
    rw [t.property.2.2.2 i z hz, map_zero]

@[simp] theorem originalHodgeCore_value (t : ActualNativeCores.TwoForm A F B R)
    (i : (A).Chart) (z : (A).Model) :
    (originalHodgeCore x d n S hS hAb pos anchor hn Q hReduction t).val i z =
      (H).star i z (t.val i z) := rfl

/-- The global original I01 operation squares to the identity, including
zero-outside values rather than silently dropping those values. -/
theorem originalHodgeCore_involution (t : ActualNativeCores.TwoForm A F B R) :
    originalHodgeCore x d n S hS hAb pos anchor hn Q hReduction
      (originalHodgeCore x d n S hS hAb pos anchor hn Q hReduction t) = t := by
  apply Subtype.ext
  funext i z
  change (H).star i z ((H).star i z (t.val i z)) = t.val i z
  by_cases hz : z ∈ (A).domain i
  · exact (H).involution i z hz (t.val i z)
  · have ht0 : t.val i z = 0 := t.property.2.2.2 i z hz
    calc
      (H).star i z ((H).star i z (t.val i z)) = (H).star i z ((H).star i z 0) :=
        congrArg (fun T => (H).star i z ((H).star i z T)) ht0
      _ = 0 := by simp only [map_zero]
      _ = t.val i z := ht0.symm

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P030ExactHodge
