import K036PhysicalPairs
import K036CapDiagonalIncoming
import K036CapDiagonalOutgoing
import K036SourceExtensionality
import K036CompactDiagonal
import K036OriginalDiagonal
set_option linter.unusedSectionVars false
set_option synthInstance.maxHeartbeats 300000

set_option quotPrecheck false
set_option maxRecDepth 8192
set_option maxHeartbeats 3300000

section K036ReusedSlice0

/-! Original helper P043RotationMixedAlgebra; exact post-import bytes follow. -/
section SourceAssemblyPart3

/-! The remaining mixed equations are consequences of the actual branch
diagonals and the two geometrically proved mixed equations. All maps are
the unchanged original compact, cap and cylinder maps. -/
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
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationMixedAlgebra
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
  (di mi dout mout : ℝ) (a0 : incomingCapBall)
attribute [local instance] physicalPairTopology
local notation "P" => P026Original.ofOriginal x d n S hS hAb pos anchor hn w.Q hR
local notation "A" => OriginalCore S 1 R1
local notation "B" => P043RotationCompactCaps.CapPair x d n S hS hAb anchor hn w D26
local notation "C" => P043RotationSelectedCore.Core x d n S hS hAb anchor hn w.Q.D7 (P).D28 (P).D29
local notation "Cf" => P043RotationCompactOriginal.linear x d n S hn anchor w hS hAb pos hR R1
local notation "Cg" => P043RotationCompactCaps.linear x d n S hS hAb anchor hn w pos hR D26
local notation "Af" => P043RotationCompactToOriginal.linear x d n S hS hAb anchor hn w pos hR R1

local notation "G" => toCylinders x d n S hS hAb pos anchor hR tau hn w D26 R1 di mi dout mout
local notation "Gi" => fromCylinders x d n S hS hAb pos anchor hR tau hn w D26 R1 di mi dout mout
local notation "F" => capsForward x d n S hS hAb anchor hn w D26 di mi dout mout
local notation "Fi" => capsBackward x d n S hS hAb anchor hn w D26 di mi dout mout
local notation "Bg" => compactBackward x d n S hS hAb pos anchor hR hn w D26 a0

private theorem pair_read_diagonal {I O : Type*} (b c : I × O)
    (hi : b.1 = c.1) (ho : b.2 = c.2) : b = c :=
  Prod.ext hi ho

theorem original_diagonal (a : A) : Af (Cf a)+Gi (G a)=a := by
  p053_kernel_application (P043RotationOriginalDiagonal.diagonal x d n S hS hAb pos anchor hR tau hn w D26 R1 di mi dout mout a) []

theorem caps_diagonal (b : B) : Bg (Cg b)+Fi (F b)=b := by
  p053_kernel_application (pair_read_diagonal (Bg (Cg b)+Fi (F b)) b)
    [P043RotationCapDiagonals.incoming x d n S hS hAb anchor hn w pos hR D26 di mi dout mout b.1 b.2 a0,
     P043RotationCapDiagonals.outgoing x d n S hS hAb anchor hn w pos hR D26 di mi dout mout b.1 b.2]

theorem compact_diagonal (c : C) : Cf (Af c)+Cg (Bg c)=c := by
  p053_kernel_application (P043RotationCompactDiagonal.core_diagonal x d n S hS hAb anchor hn w pos hR D26 R1 c a0) []

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationMixedAlgebra

end
end SourceAssemblyPart3

end K036ReusedSlice0
