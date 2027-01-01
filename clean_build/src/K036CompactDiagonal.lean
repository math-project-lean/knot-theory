import K036CompactRecovery
set_option linter.unusedSectionVars false

set_option quotPrecheck false
set_option maxRecDepth 8192
set_option maxHeartbeats 3300000

section K036ReusedSlice1

/-! Original helper P043RotationCompactDiagonal; exact post-import bytes follow. -/
section SourceAssemblyPart3

/-! The actual compact diagonal of R Rinv. Each inverse factory reads as
the original fC or gC times the same full selected field. Full-arrow
transport and the actual cutoff circle identity close the whole core. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 300000
set_option maxRecDepth 8192
open Set Function Filter Topology Manifold
open scoped ContDiff Manifold Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationCompactDiagonal
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint ASDCharacteristicNumbers
open KnotHolonomy.FullContracts20261013.ASDNormalConventions
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001
open Geometry.GG02 Geometry.GG02.NormalizedFamily809 Geometry.GG26CanonicalFibre GG28Construction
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
attribute [local instance] compactSlotTopology
local notation "D" => P026Original.ofOriginal x d n S hS hAb pos anchor hn w.Q hR
local notation "Core" => P043RotationSelectedCore.Core x d n S hS hAb anchor hn w.Q.D7 (D).D28 (D).D29
local notation "full" s => P043RotationSelectedSource.fullSection x d n S hS hAb anchor hn w.Q.D7 (D).D28 (D).D29 s
local notation "data" s => P043RotationCompactToOriginal.fullData x d n S hS hAb anchor hn w pos hR s
local notation "proj" i => (normalized809Family x d n S hn w.Q.D7.charts.beta i).projection
local notation "dom" i => (normalized809Family x d n S hn w.Q.D7.charts.beta i).domain
variable (R1 : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S)
  (originalNativeAdjoint S) 1)

theorem forward_backward (s : Core) (a : incomingCapBall) :
    P043RotationCompactColumns.forward x d n S hS hAb anchor hn w pos hR D26 R1
      (P043RotationCompactColumns.backward x d n S hS hAb anchor hn w pos hR D26 R1 a s)=s := by
  let original := P043RotationCompactToOriginal.core x d n S hS hAb anchor hn w pos hR s R1
  let fromIncoming := P043RotationCompactToIncoming.core x d n S hS hAb anchor hn w pos hR D26 s a
  let fromOutgoing := P043RotationCompactToOutgoing.core x d n S hS hAb anchor hn w pos hR D26 s
  let c := P043RotationCompactColumns.forward x d n S hS hAb anchor hn w pos hR D26 R1
    (original, fromIncoming, fromOutgoing)
  p053_kernel_application (compact_recovery x d n S hS hAb anchor hn w pos hR s c)
    [P043RotationCompactOriginal.one x d n S hn anchor w hS hAb pos hR R1 original,
     P043RotationCompactCaps.one x d n S hS hAb anchor hn w pos hR D26 fromIncoming fromOutgoing,
     P043RotationCompactColumns.forward_read x d n S hS hAb anchor hn w pos hR D26 R1
       (original, fromIncoming, fromOutgoing),
     original_one_inverse x d n S hS hAb anchor hn w pos hR R1 s,
     caps_one_inverse x d n S hS hAb anchor hn w pos hR D26 s a]

theorem core_diagonal (s : Core) (a : incomingCapBall) :
    P043RotationCompactOriginal.core x d n S hn anchor w hS hAb pos hR R1
      (P043RotationCompactToOriginal.core x d n S hS hAb anchor hn w pos hR s R1)+
    P043RotationCompactCaps.core x d n S hS hAb anchor hn w pos hR D26
      (P043RotationCompactToIncoming.core x d n S hS hAb anchor hn w pos hR D26 s a)
      (P043RotationCompactToOutgoing.core x d n S hS hAb anchor hn w pos hR D26 s)=s := by
  p053_kernel_application (forward_backward x d n S hS hAb anchor hn w pos hR D26 R1 s a) []

#print axioms core_diagonal
#print axioms forward_backward
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationCompactDiagonal

end
end SourceAssemblyPart3
end K036ReusedSlice1
