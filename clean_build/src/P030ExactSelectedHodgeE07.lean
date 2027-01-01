import P030ExactSelectedHodgeLaws
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Analytic.E07

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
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

/-- Construct the actual I01 compact SD family with the selected D7/D8
Hodge. The published canonical Analytic.E07 pointwise projection and its
own full-domain smooth, deck, overlap and fixed laws are used materially.
Does not assert the separate high-order approximation theorem E07. -/
def originalE07SelfDual (t : ActualNativeCores.TwoForm A F ((P).D28.native) ((P).D29.tensor.alternating 2)) :
    ActualNativeCores.SelfDual A F ((P).D28.native) ((P).D29.tensor.alternating 2) H := by
  let s : NativeCompactCore.RawFamily A
      (fun i => NativeAlternating (A).dimension 2 (F i)) :=
    fun i z => nativeSelfDualProjection A F H i z (t.val i z)
  refine ⟨⟨s, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro i
    exact nativeSelfDualProjection_smooth A F H i (t.val i) (NativeCompactCore.core_smooth t i)
  · constructor
    · intro i g z hz
      change nativeSelfDualProjection A F H i ((A).deck i g z) (t.val i ((A).deck i g z)) =
        ((P).D29.tensor.alternating 2).toNativeLinearTransport.deck i g z (nativeSelfDualProjection A F H i z (t.val i z))
      rw [(NativeCompactCore.core_compatible t).1 i g z hz]
      exact nativeSelfDualProjection_deck A F ((P).D28.native) H ((P).D29.tensor.alternating 2) HL i g z hz (t.val i z)
    · intro a z hz
      change nativeSelfDualProjection A F H ((A).targetChart a) ((A).arrow a z)
          (t.val ((A).targetChart a) ((A).arrow a z)) =
        ((P).D29.tensor.alternating 2).toNativeLinearTransport.overlap a z
          (nativeSelfDualProjection A F H ((A).sourceChart a) z (t.val ((A).sourceChart a) z))
      rw [(NativeCompactCore.core_compatible t).2 a z hz]
      exact nativeSelfDualProjection_overlap A F ((P).D28.native) H ((P).D29.tensor.alternating 2) HL a z hz (t.val ((A).sourceChart a) z)
  · obtain ⟨K, hK, htK⟩ := NativeCompactCore.core_compactlySupported t
    refine ⟨K,hK,?_⟩
    intro i z hz hp
    change nativeSelfDualProjection A F H i z (t.val i z) = 0
    rw [htK i z hz hp]
    simp [nativeSelfDualProjection]
  · intro i z hz
    change nativeSelfDualProjection A F H i z (t.val i z) = 0
    rw [t.property.2.2.2 i z hz]
    simp [nativeSelfDualProjection]
  · intro i z hz
    change (H).star i z (nativeSelfDualProjection A F H i z (t.val i z)) =
      nativeSelfDualProjection A F H i z (t.val i z)
    exact nativeSelfDualProjection_fixed A F H i z hz (t.val i z)

@[simp] theorem originalE07SelfDual_value (t : ActualNativeCores.TwoForm A F ((P).D28.native) ((P).D29.tensor.alternating 2))
    (i : (A).Chart) (z : (A).Model) :
    (originalE07SelfDual x d n S hS hAb pos anchor hn Q hReduction t).val.val i z =
      nativeSelfDualProjection A F H i z (t.val i z) := rfl

/-- On an already H-fixed original form, this receiver does not replace the
value with a new input. Products and smoothness retain the same actual carrier. -/
theorem originalE07SelfDual_value_of_fixed (t : ActualNativeCores.TwoForm A F ((P).D28.native) ((P).D29.tensor.alternating 2))
    (i : (A).Chart) (z : (A).Model) (ht : (H).star i z (t.val i z) = t.val i z) :
    (originalE07SelfDual x d n S hS hAb pos anchor hn Q hReduction t).val.val i z =
      t.val i z := by
  rw [originalE07SelfDual_value, nativeSelfDualProjection, ht, ← two_smul ℝ,
    smul_smul]
  norm_num

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P030ExactHodge
