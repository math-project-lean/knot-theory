import P043RotationWholeTargetMapsTail
set_option linter.unusedSectionVars false
set_option quotPrecheck false
set_option linter.unusedSectionVars false

/-! Preserved module: P043RotationWholeTargetMaps. -/
section P043WholeTargetAssemblyPart2

/-! The actual genuine scalar plus self-dual-two forward rotation on the
literal five original channels. The target inverse belongs to P049. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 2900000
set_option synthInstance.maxHeartbeats 600000
set_option maxRecDepth 8192
open Set Function
open scoped Topology ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationWholeTarget
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint ASDCharacteristicNumbers
open KnotHolonomy.FullContracts20261013.ASDNormalConventions
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001 SourceActualIncomingUnknotCollar001 SourceActualCapAttachment
open Geometry.GG02 Geometry.GG02.NormalizedFamily809 Geometry.GG26CanonicalFibre
open P037SameWitness P043OriginalProductCores P043NativeChannelCores
open KnotHolonomy.P002I02 KnotHolonomy.P036OriginalNativePhysicalCore
open KnotHolonomy.P036OriginalNativeHodgeData KnotHolonomy.P043OriginalWeight
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S) (pos : PositiveNormalConvention S)
  (anchor : Circle) (hn : 0<n) (w : Paired x d n S hn anchor)
  (hR : ReductionEndCondition S.bundle S.normalReduction)
  (tau : capAttachmentTimeOpen x d) (D26 : GG26Data x d S hS hAb anchor)
  {reducible : Bool→Prop}
  (hphi : KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S reducible)
  (mu : Bool→ℝ)
  (R0 : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S) (originalNativeAdjoint S) 0)
  (Ra : NativeAlternatingTensorData (originalNativeAtlas S) (OriginalNativeColour S) (originalNativeAdjoint S) 2)
  (R2 : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S) (originalNativeAdjoint S) 2)
attribute [local instance] p043RotationWholeTargetMapsTailAttachmentTopology
local notation "Cap" => P043N01ActualChannels.caps (x:=x) (d:=d) (n:=n) (S:=S)
  (hn:=hn) (hS:=hS) (hAb:=hAb) (anchor:=anchor) (w:=w) (D26:=D26)
  (reducible:=reducible) (mu:=mu)
local notation "C" => P043N01ActualChannels.compact (x:=x) (d:=d) (n:=n) (S:=S)
  (hn:=hn) (hS:=hS) (hAb:=hAb) (anchor:=anchor) (w:=w)
  (hphi:=hphi) (mu:=mu) (pos:=pos) (hReduction:=hR)
local notation "D" => P043N01ActualChannels.cylinders (x:=x) (d:=d) (n:=n) (S:=S)
  (hn:=hn) (hS:=hS) (hAb:=hAb) (anchor:=anchor) (w:=w) (D26:=D26)
  (hphi:=hphi) (mu:=mu)
local notation "δ" => effectiveRate (reducible:=reducible) (delta:=S.delta)
local notation "A" => (OriginalCore S 0 R0×SelfDualCore S hS Ra)
local notation "Fm" => MinusTargetCore S hS R0 Ra Cap

-- Readback block. Keep the two original summands explicit in each instance.
-- All projections, coercions and arithmetic are elaborated over abstract modules.
section TargetProjection
variable (src : Type*) (base : Type*) (ends : Bool → Type*)
  [AddCommMonoid src] [Module ℝ src] [AddCommMonoid base] [Module ℝ base]
  [∀ i, AddCommMonoid (ends i)] [∀ i, Module ℝ (ends i)]

private theorem firstRefl (s : src) (f : src →ₗ[ℝ] (base × (∀ i, ends i))) :
    (f s).1 = (f s).1 := rfl

private theorem sideRefl (i : Bool) (s : src) (f : src →ₗ[ℝ] (base × (∀ j, ends j))) :
    (f s).2 i = (f s).2 i := rfl
end TargetProjection

section TargetFormulas
variable (orig : Type*) (caps : Bool → Type*) (base : Type*) (ends : Bool → Type*)
  [AddCommMonoid orig] [Module ℝ orig] [∀ i, AddCommMonoid (caps i)] [∀ i, Module ℝ (caps i)]
  [AddCommMonoid base] [Module ℝ base] [∀ i, AddCommMonoid (ends i)] [∀ i, Module ℝ (ends i)]

private abbrev compactFormula (s : orig × (∀ j, caps j))
    (f : (orig × (∀ j, caps j)) →ₗ[ℝ] (base × (∀ j, ends j)))
    (a : orig →ₗ[ℝ] base) (b : (caps false × caps true) →ₗ[ℝ] base) : Prop :=
  (f s).1 = a s.1 + b (s.2 false, s.2 true)

private abbrev endFormula (i : Bool) [Neg (ends i)] (s : orig × (∀ j, caps j))
    (f : (orig × (∀ j, caps j)) →ₗ[ℝ] (base × (∀ j, ends j)))
    (a : orig →ₗ[ℝ] ends i) (b : caps i →ₗ[ℝ] ends i) : Prop :=
  (f s).2 i = -(a s.1) + b (s.2 i)
end TargetFormulas

theorem R_F_compact (s : Fm) :
    (show Prop from by
      p053_kernel_application (compactFormula A (fun j : Bool => (Cap j).TargetCore)
        (C).TargetCore (fun j : Bool => (D j).TargetCore))
        [s, (R_F x d n S hS hAb pos anchor hn w hR tau D26 hphi mu R0 Ra R2),
         (P043RotationCompactOriginalTarget.linear x d n S hS hAb anchor hn w pos hR R0 Ra R2),
         (P043RotationCompactCapsTarget.linear x d n S hS hAb anchor hn w pos hR D26
          (δ false) (mu false) (δ true) (mu true))]) := by
  p053_kernel_application (firstRefl Fm (C).TargetCore (fun j : Bool => (D j).TargetCore))
    [s, (R_F x d n S hS hAb pos anchor hn w hR tau D26 hphi mu R0 Ra R2)]

theorem R_F_incoming (s : Fm) :
    (show Prop from by
      p053_kernel_application (endFormula A (fun j : Bool => (Cap j).TargetCore)
        (C).TargetCore (fun j : Bool => (D j).TargetCore) false)
        [s, (R_F x d n S hS hAb pos anchor hn w hR tau D26 hphi mu R0 Ra R2),
         (P043OriginalIncomingPhysicalForward.targetLinear x d n S hS hAb pos anchor hR tau hn w D26
        Ra R2 R0 (δ false) (mu false)),
         (P043CoreCapCylinderPhysicalTarget.Incoming.toCylinder x d n hn S hS hAb anchor w.B D26
          (δ false) (mu false) (δ false) (mu false))]) := by
  p053_kernel_application (sideRefl Fm (C).TargetCore (fun j : Bool => (D j).TargetCore) false)
    [s, (R_F x d n S hS hAb pos anchor hn w hR tau D26 hphi mu R0 Ra R2)]

theorem R_F_outgoing (s : Fm) :
    (show Prop from by
      p053_kernel_application (endFormula A (fun j : Bool => (Cap j).TargetCore)
        (C).TargetCore (fun j : Bool => (D j).TargetCore) true)
        [s, (R_F x d n S hS hAb pos anchor hn w hR tau D26 hphi mu R0 Ra R2),
         (P043OriginalOutgoingPhysicalForward.targetLinear x d n S hS hAb pos anchor hn w D26
        Ra R2 R0 (δ true) (mu true)),
         (P043CoreCapCylinderPhysicalTarget.Outgoing.toCylinder x d n hn S hS hAb anchor w.B D26
          (δ true) (mu true) (δ true) (mu true))]) := by
  p053_kernel_application (sideRefl Fm (C).TargetCore (fun j : Bool => (D j).TargetCore) true)
    [s, (R_F x d n S hS hAb pos anchor hn w hR tau D26 hphi mu R0 Ra R2)]

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationWholeTarget

end
end P043WholeTargetAssemblyPart2
