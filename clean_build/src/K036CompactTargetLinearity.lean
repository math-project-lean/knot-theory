import K036TargetLinear
set_option linter.unusedSectionVars false

/-! Whole target assembly: complete original post-import bodies in closed scopes.
Compilation layout only; original public namespaces and statements are preserved. -/

/-! Preserved module: P043N04CompactTargetAssembly. -/
section P043WholeTargetAssemblyPart1
set_option maxErrors 1

/-! Preserved helper module: P043RotationCompactTargetColumns. -/
section P043N04CompactTargetAssemblyPart4

/-! Bundled actual genuine compact target forward column on the same Paired/Q/B. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 600000
set_option maxRecDepth 8192
open Set Function Filter Topology Manifold
open scoped ContDiff Manifold Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationCompactTargetColumns
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint ASDCharacteristicNumbers
open KnotHolonomy.FullContracts20261013.ASDNormalConventions
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001
open Geometry.GG02 Geometry.GG02.NormalizedFamily809 Geometry.GG26CanonicalFibre
open P037SameWitness P037PairedNative P037OriginalSourceSections
open KnotHolonomy.P002I02 KnotHolonomy.P036OriginalNativePhysicalCore
open KnotHolonomy.ContractRevision20261110.SourceActualIncomingUnknotCollar001
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S) (anchor : Circle) (hn : 0<n)
  (w : Paired x d n S hn anchor) (pos : PositiveNormalConvention S)
  (hR : ReductionEndCondition S.bundle S.normalReduction)
  (D26 : GG26Data x d S hS hAb anchor)
local instance forwardTarget1 : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
local notation "D" => P026Original.ofOriginal x d n S hS hAb pos anchor hn w.Q hR
local notation "QF" => originalCoefficientFamily x d n S hn anchor w hS hAb pos hR
local notation "Core" => P043RotationSelectedTarget.TargetCore x d n S hS hAb anchor hn w pos hR

variable
  (R0 : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S)
    (originalNativeAdjoint S) 0)
  (Ra : NativeAlternatingTensorData (originalNativeAtlas S) (OriginalNativeColour S)
    (originalNativeAdjoint S) 2)
  (R2 : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S)
    (originalNativeAdjoint S) 2)
  (di mi dout mout : ℝ)
local notation "Original" => P043RotationCompactOriginalTarget.Input x d n S hS R0 Ra
local notation "Caps" => P043RotationCompactCapsTarget.Input x d n S hS hAb anchor hn w D26 di mi dout mout
abbrev Input := Original × Caps

def forward : Input x d n S hS hAb anchor hn w D26 R0 Ra di mi dout mout→ₗ[ℝ]Core :=
  (P043RotationCompactOriginalTarget.linear x d n S hS hAb anchor hn w pos hR R0 Ra R2).comp
      (LinearMap.fst ℝ Original Caps)+
    (P043RotationCompactCapsTarget.linear x d n S hS hAb anchor hn w pos hR D26 di mi dout mout).comp
      (LinearMap.snd ℝ Original Caps)

theorem forward_apply (a : Input x d n S hS hAb anchor hn w D26 R0 Ra di mi dout mout) :
    forward x d n S hS hAb anchor hn w pos hR D26 R0 Ra R2 di mi dout mout a=
      P043RotationCompactOriginalTarget.core x d n S hS hAb anchor hn w pos hR R0 Ra R2 a.1.1 a.1.2+
        P043RotationCompactCapsTarget.core x d n S hS hAb anchor hn w pos hR D26 di mi dout mout
          a.2.1 a.2.2 := by
  p053_kernel_application (Eq.refl (forward x d n S hS hAb anchor hn w pos hR D26 R0 Ra R2 di mi dout mout a)) []

#print axioms forward
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationCompactTargetColumns

end
end P043N04CompactTargetAssemblyPart4

end P043WholeTargetAssemblyPart1

#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationCapTargetLinearity.outgoing_two_add
