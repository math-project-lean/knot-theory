import K036ExplicitApplication
import K036CapSquareReads
set_option linter.unusedSectionVars false

set_option quotPrecheck false
set_option maxRecDepth 8192
set_option maxHeartbeats 3300000

section K036ReusedSlice0
section P043SourceWholeInverseAssemblyPart1


/-! Literal source/inverse helper assembly; original file scopes are isolated below. -/

/-! Original helper P043RotationCapDiagonals; exact post-import bytes follow. -/
section SourceAssemblyPart1

/-! Both complete physical cap diagonal identities of the original source
rotation. The other cap's compact contribution is already zero in the
literal own-cap reading of the full compact core. -/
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
open Set Function Manifold
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationCapDiagonals
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint ASDCharacteristicNumbers
open KnotHolonomy.FullContracts20261013.ASDNormalConventions
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceOpenCollarGluing
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment SourceActualIncomingUnknotCollar001
open Geometry.GG02 Geometry.GG26CanonicalFibre Geometry.GG40OutgoingAuxiliary GG40OutgoingAuxiliary
open P037OriginalFlat P037ActualNative P037IncomingGeometry P043RotationNativeCoordinates
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S) (anchor : Circle) (hn : 0<n)
  (w : P037SameWitness.Paired x d n S hn anchor) (pos : PositiveNormalConvention S)
  (hR : ReductionEndCondition S.bundle S.normalReduction)
  (D26 : GG26Data x d S hS hAb anchor) (di mi dout mout : ℝ)
local notation "Qi" => P043IncomingPhysicalChannel.channel x d n hn S hS hAb anchor w.B D26 di mi
local notation "Qo" => P043OutgoingPhysical.channel x d n hn S hS hAb anchor w.B D26 dout mout
local notation "compact" => P043RotationCompactCaps.core x d n S hS hAb anchor hn w pos hR D26
local notation "TCi" => P043CoreCapCylinderPhysicalSource.Incoming.toCap x d n hn S hS hAb anchor w.B D26 di mi di mi
local notation "TZi" => P043CoreCapCylinderPhysicalSource.Incoming.toCylinder x d n hn S hS hAb anchor w.B D26 di mi di mi
local notation "TCo" => P043CoreCapCylinderPhysicalSource.Outgoing.toCap x d n hn S hS hAb anchor w.B D26 dout mout dout mout
local notation "TZo" => P043CoreCapCylinderPhysicalSource.Outgoing.toCylinder x d n hn S hS hAb anchor w.B D26 dout mout dout mout

local notation "N" => ActualOutgoingAuxiliaryNativeCap x d n hn
local notation "CS" => P037OutgoingAtlas.chartedSpace x d n hn S anchor w.B
attribute [local instance] sumOutCore1 outDiagonalSourceAdd
local notation "C" => P043OutgoingPhysical.oldCharts x d n hn S anchor w.B hS
local notation "cv" => P043OutgoingPhysical.oldCharts_cover x d n hn S anchor w.B hS
local notation "old" s => P043RotationOutgoingPhysicalSource.oldCore x d n S hS hAb anchor hn w D26 (r := 1) s

private abbrev sumReads {Q : Type*} [Add Q] (a b z : Q) : Prop :=
  a + b = z

private theorem viaRead {Q V : Type*} [Add Q] (f : Q → V)
    (a b z : Q) (hinj : Function.Injective f)
    (he : f (a + b) = f z) : sumReads a b z := hinj he

theorem outgoing (si : (Qi).SourceCore) (so : (Qo).SourceCore) :
    (show Prop from by
      p053_kernel_application (@sumReads (Qo).SourceCore inferInstance)
        [k036_call (P043RotationCompactToOutgoing.core x d n S hS hAb anchor hn w pos hR D26)
           [k036_call (compact) [si, so]],
         TCo (TZo so), so]) := by
  let l := k036_call (P043RotationCompactToOutgoing.core x d n S hS hAb anchor hn w pos hR D26)
    [k036_call (compact) [si, so]]
  let r := TCo (TZo so)
  let read := P043RotationOutgoingPhysicalSource.oldCore x d n S hS hAb anchor hn w D26 (r := 1)
  let add := @HAdd.hAdd (Qo).SourceCore (Qo).SourceCore (Qo).SourceCore inferInstance
  let hadd := k036_call
    (P043RotationCapSourceLinearity.oldCore_add (r := 1) x d n S hS hAb anchor hn w D26) [l,r]
  let hcompact := k036_call
    (P043RotationCompactCapsRoundtrip.outgoing_square x d n S hS hAb anchor hn w pos hR D26)
    [si,so]
  let hcylinder := k036_call (old_tangent_square x d n S hS hAb anchor hn w D26 dout mout) [so]
  let equal := k036_call (cap_eq_of_square_reads x d n S hS hAb anchor hn w)
    [k036_call (read) [l], k036_call (read) [r], k036_call (read) [k036_call (add) [l,r]],
     k036_call (read) [so], hadd, hcompact, hcylinder]
  p053_kernel_application (@viaRead (Qo).SourceCore
    (P043RotationOutgoingCapSource.CapCore x d n S hS hAb anchor hn w 1) inferInstance)
    [read, l, r, so,
     P043RotationCapPhysicalReadbacks.outgoing_oldCore_injective x d n S hS hAb anchor hn w D26 (r := 1),
     equal]

#print axioms outgoing
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationCapDiagonals

end
end SourceAssemblyPart1

end P043SourceWholeInverseAssemblyPart1
end K036ReusedSlice0
