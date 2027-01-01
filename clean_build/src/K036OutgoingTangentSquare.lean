import P053KernelApplication
import K036CapColumns
import K036LocalPhysicalSquare
import K036CapSourceOriginalRead
import K036IncomingCapSquare
import K036OutgoingCapSquare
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
local instance squareOutCore1 : T2Space N := outgoingNativeAuxiliary_hausdorff x d n hn
local notation "C" => P043OutgoingPhysical.oldCharts x d n hn S anchor w.B hS
local notation "cv" => P043OutgoingPhysical.oldCharts_cover x d n hn S anchor w.B hS
local notation "old" s => P043RotationOutgoingPhysicalSource.oldCore x d n S hS hAb anchor hn w D26 s

local instance tangentSquareNorm : NormedAddCommGroup (InitialFibre x d S hS hAb anchor) :=
    P043InitialFibreInstances.normed x d S hS hAb anchor
local instance tangentSquareInner : InnerProductSpace ℝ (InitialFibre x d S hS hAb anchor) :=
    P043InitialFibreInstances.inner x d S hS hAb anchor

theorem old_tangent_square (so : (Qo).SourceCore) (p : N) (v : Fin 1 → E4) :
    letI := CS
    tangent x d S hS hAb anchor (𝓡 4) C cv (old (TCo (TZo so))) p v =
      (P043RotationOutgoingCapCutoff.f x d n S hn anchor w.B hS p)^2 •
        tangent x d S hS hAb anchor (𝓡 4) C cv (old so) p v := by
  letI := CS
  let right := TCo (TZo so)
  let t := fun core => tangent x d S hS hAb anchor (𝓡 4) C cv core p v
  let hF := P043CoreCapCylinderRoundtrip.Outgoing.cap_roundtrip_tangent
    x d n hn S hS hAb anchor w.B D26 dout mout dout mout so p v
  let hy := congrArg t (P043RotationCapPhysicalReadbacks.outgoing_capLift
    x d n S hS hAb anchor hn w D26 dout mout right)
  let hz := congrArg t (P043RotationCapPhysicalReadbacks.outgoing_capLift
    x d n S hS hAb anchor hn w D26 dout mout so)
  let f0 := P043RotationOutgoingCapCutoff.f x d n S hn anchor w.B hS p
  let hScale := congrArg (fun y : InitialFibre x d S hS hAb anchor => f0^2 • y) hz
  p053_kernel_application (hy.symm.trans (hF.trans hScale)) []

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationCapDiagonals

end
end SourceAssemblyPart1

end P043SourceWholeInverseAssemblyPart1
end K036ReusedSlice0
