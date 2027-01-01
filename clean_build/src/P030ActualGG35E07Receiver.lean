import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG35

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option maxRecDepth 4096
set_option maxHeartbeats 600000
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false

open Set Function MeasureTheory
open scoped Topology ContDiff

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Analytic.E07
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open KnotHolonomy.ContractRevision20261110.SourceActualTwoCapGluing001
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open ASDNormalConventions ASDCharacteristicNumbers
open P026OriginalContext GG28Construction NativeInvariantSmoothing P030ExactHodge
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
local notation "D" => P030Original.originalGG34GG35 x d n S hS hAb pos anchor hn Q hReduction
local notation "H" => (D).1.hodge
local notation "HL" => (D).2.laws


/-- The original E07 projection/core construction, with the produced GG35
law field used directly in both native compatibility proofs. The already
verified value, smoothness, support and fixed-point proofs are reused.
The accepted E07 prefix and all preceding native files stay unchanged. -/
def actualOriginalSelfDualFromGG35
    (t : ActualNativeCores.TwoForm A F ((P).D28.native) ((P).D29.tensor.alternating 2)) :
    ActualNativeCores.SelfDual A F ((P).D28.native) ((P).D29.tensor.alternating 2) H := by
  let old := originalE07SelfDual x d n S hS hAb pos anchor hn Q hReduction t
  refine ⟨⟨old.val.val, ?_, ?_, ?_, ?_⟩, ?_⟩
  · exact NativeCompactCore.core_smooth old.val
  · constructor
    · intro i g z hz
      change nativeSelfDualProjection A F H i ((A).deck i g z) (t.val i ((A).deck i g z)) =
        ((P).D29.tensor.alternating 2).toNativeLinearTransport.deck i g z
          (nativeSelfDualProjection A F H i z (t.val i z))
      rw [(NativeCompactCore.core_compatible t).1 i g z hz]
      exact nativeSelfDualProjection_deck A F ((P).D28.native) H ((P).D29.tensor.alternating 2)
        HL i g z hz (t.val i z)
    · intro a z hz
      change nativeSelfDualProjection A F H ((A).targetChart a) ((A).arrow a z)
          (t.val ((A).targetChart a) ((A).arrow a z)) =
        ((P).D29.tensor.alternating 2).toNativeLinearTransport.overlap a z
          (nativeSelfDualProjection A F H ((A).sourceChart a) z (t.val ((A).sourceChart a) z))
      rw [(NativeCompactCore.core_compatible t).2 a z hz]
      exact nativeSelfDualProjection_overlap A F ((P).D28.native) H ((P).D29.tensor.alternating 2)
        HL a z hz (t.val ((A).sourceChart a) z)
  · exact NativeCompactCore.core_compactlySupported old.val
  · exact old.val.property.2.2.2
  · exact old.property

/-- Equality of the whole original I01 compact SD core, not merely a
pointwise coefficient or a newly selected comparison object. -/
theorem actualOriginalSelfDualFromGG35_same_original
    (t : ActualNativeCores.TwoForm A F ((P).D28.native) ((P).D29.tensor.alternating 2)) :
    actualOriginalSelfDualFromGG35 x d n S hS hAb pos anchor hn Q hReduction t =
      originalE07SelfDual x d n S hS hAb pos anchor hn Q hReduction t :=
  Subtype.ext (Subtype.ext rfl)

theorem actualOriginalSelfDualFromGG35_value
    (t : ActualNativeCores.TwoForm A F ((P).D28.native) ((P).D29.tensor.alternating 2))
    (i : (A).Chart) (z : (A).Model) :
    (actualOriginalSelfDualFromGG35 x d n S hS hAb pos anchor hn Q hReduction t).val.val i z =
      nativeSelfDualProjection A F H i z (t.val i z) := rfl

theorem actualOriginalSelfDualFromGG35_fixed
    (t : ActualNativeCores.TwoForm A F ((P).D28.native) ((P).D29.tensor.alternating 2))
    (i : (A).Chart) (z : (A).Model) (hz : z ∈ (A).domain i) :
    (H).star i z ((actualOriginalSelfDualFromGG35 x d n S hS hAb pos anchor hn Q hReduction t).val.val i z) =
      (actualOriginalSelfDualFromGG35 x d n S hS hAb pos anchor hn Q hReduction t).val.val i z :=
  (actualOriginalSelfDualFromGG35 x d n S hS hAb pos anchor hn Q hReduction t).property i z hz

#print axioms actualOriginalSelfDualFromGG35
#print axioms actualOriginalSelfDualFromGG35_same_original
#print axioms actualOriginalSelfDualFromGG35_value
#print axioms actualOriginalSelfDualFromGG35_fixed
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Analytic.E07
