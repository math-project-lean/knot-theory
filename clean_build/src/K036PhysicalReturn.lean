import K036PhysicalAlgebra
set_option linter.unusedSectionVars false
set_option synthInstance.maxHeartbeats 300000

set_option quotPrecheck false
set_option maxRecDepth 8192
set_option maxHeartbeats 3300000

section K036ReusedSlice0
section SourceAssemblyPart6

/-! The literal mixed identity follows from the actual component diagonals
and the two independently constructed geometric mixed identities. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 3300000
set_option maxRecDepth 8192
open Set Function
open scoped Topology ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationIncomingMixed
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint ASDCharacteristicNumbers
open KnotHolonomy.FullContracts20261013.ASDNormalConventions
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001 SourceActualIncomingUnknotCollar001 SourceActualCapAttachment
open Geometry.GG02 Geometry.GG02.NormalizedFamily809 Geometry.GG26CanonicalFibre
open P037SameWitness
open KnotHolonomy.P002I02 KnotHolonomy.P036OriginalNativePhysicalCore
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S) (pos : PositiveNormalConvention S)
  (anchor : Circle) (hR : ReductionEndCondition S.bundle S.normalReduction)
  (tau : capAttachmentTimeOpen x d) (hn : 0<n) (w : Paired x d n S hn anchor)
  (D26 : GG26Data x d S hS hAb anchor)
  (R1 : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S) (originalNativeAdjoint S) 1)
  (delta mu : ℝ)
attribute [local instance] P043RotationMixedAlgebra.physicalPairTopology
local notation "P" => P026Original.ofOriginal x d n S hS hAb pos anchor hn w.Q hR
local notation "C" => P043RotationSelectedCore.Core x d n S hS hAb anchor hn w.Q.D7 (P).D28 (P).D29
local notation "Af" => P043RotationCompactToOriginal.linear x d n S hS hAb anchor hn w pos hR R1
local notation "Q" => P043IncomingCylinderChannel.channel x d n hn S hS hAb anchor w.B D26 delta mu
local notation "G" => P043OriginalIncomingPhysicalForward.sourceLinear x d n S hS hAb pos anchor hR tau hn w D26 R1 delta mu
local notation "F" => P043CoreCapCylinderPhysicalSource.Incoming.toCylinder x d n hn S hS hAb anchor w.B D26 delta mu delta mu
variable (a0 : incomingCapBall)
local notation "Bg" => P043RotationCompactToIncoming.linear x d n S hS hAb anchor hn w pos hR D26 a0

theorem cylinder_from_compact (s : C) : G (Af s)=F (Bg s) := by
  p053_kernel_application (congrArg Prod.fst
    (P043RotationMixedAlgebra.cylinders_from_compact
      x d n S hS hAb pos anchor hR tau hn w D26 R1 delta mu 0 0 a0 s)) []

#print axioms cylinder_from_compact
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationIncomingMixed

end
end SourceAssemblyPart6

section SourceAssemblyPart8

/-! The literal mixed identity follows from the actual component diagonals
and the two independently constructed geometric mixed identities. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 3300000
set_option maxRecDepth 8192
open Set Function
open scoped Topology ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationOutgoingMixed
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint ASDCharacteristicNumbers
open KnotHolonomy.FullContracts20261013.ASDNormalConventions
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001 SourceActualIncomingUnknotCollar001
open Geometry.GG02 Geometry.GG02.NormalizedFamily809 Geometry.GG26CanonicalFibre
open P037SameWitness
open KnotHolonomy.P002I02 KnotHolonomy.P036OriginalNativePhysicalCore
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S) (pos : PositiveNormalConvention S)
  (anchor : Circle) (hn : 0<n) (w : Paired x d n S hn anchor)
  (hR : ReductionEndCondition S.bundle S.normalReduction)
  (D26 : GG26Data x d S hS hAb anchor)
  (R1 : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S) (originalNativeAdjoint S) 1)
  (delta mu : ℝ)
attribute [local instance] P043RotationMixedAlgebra.physicalPairTopology
local notation "P" => P026Original.ofOriginal x d n S hS hAb pos anchor hn w.Q hR
local notation "C" => P043RotationSelectedCore.Core x d n S hS hAb anchor hn w.Q.D7 (P).D28 (P).D29
local notation "Af" => P043RotationCompactToOriginal.linear x d n S hS hAb anchor hn w pos hR R1
local notation "G" => P043OriginalOutgoingPhysicalForward.sourceLinear x d n S hS hAb pos anchor hn w D26 R1 delta mu
local notation "F" => P043CoreCapCylinderPhysicalSource.Outgoing.toCylinder x d n hn S hS hAb anchor w.B D26 delta mu delta mu
local notation "Bg" => P043RotationCompactToOutgoing.linear x d n S hS hAb anchor hn w pos hR D26

theorem cylinder_from_compact (s : C) : G (Af s)=F (Bg s) := by
  p053_kernel_application (congrArg Prod.snd
    (P043RotationMixedAlgebra.cylinders_from_compact
      x d n S hS hAb pos anchor hR
        (P043RotationMixedAlgebra.proofTime x d n S anchor hn w) hn w D26 R1 0 0 delta mu
        P043RotationMixedAlgebra.proofCenter s)) []

#print axioms cylinder_from_compact
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationOutgoingMixed

end
end SourceAssemblyPart8

end K036ReusedSlice0
