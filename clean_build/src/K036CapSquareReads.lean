import K036OutgoingTangentAddition
import K036OutgoingTangentSquare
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

private theorem addSquareReads {V : Type*} [AddCommGroup V] [Module ℝ V]
    {u x y z : V} {f g : ℝ} (circle : f^2 + g^2 = 1)
    (hs : u = x + y) (hG : x = g^2 • z) (hF : y = f^2 • z) : u = z := by
  rw [hs,hG,hF,← add_smul,add_comm,circle,one_smul]

section CapReads
attribute [local instance] tangentAddNorm tangentAddInner

theorem cap_eq_of_square_reads
    (a b c z : P043RotationOutgoingCapSource.CapCore x d n S hS hAb anchor hn w 1)
    (hc : c = a + b)
    (hG : ∀ (p : N) (v : Fin 1 → E4), letI := CS;
      tangent x d S hS hAb anchor (𝓡 4) C cv a p v =
        (P043RotationOutgoingCapCutoff.g x d n S hn anchor w.B hS p)^2 •
          tangent x d S hS hAb anchor (𝓡 4) C cv z p v)
    (hF : ∀ (p : N) (v : Fin 1 → E4), letI := CS;
      tangent x d S hS hAb anchor (𝓡 4) C cv b p v =
        (P043RotationOutgoingCapCutoff.f x d n S hn anchor w.B hS p)^2 •
          tangent x d S hS hAb anchor (𝓡 4) C cv z p v) :
    c = z := by
  letI := CS
  have he : ∀ (p : N) (v : Fin 1 → E4),
      tangent x d S hS hAb anchor (𝓡 4) C cv c p v =
      tangent x d S hS hAb anchor (𝓡 4) C cv z p v := by
    intro p v
    let hSum := old_tangent_add x d n S hS hAb anchor hn w a b c p v hc
    let hCircle := P043RotationOutgoingCapCutoff.circle x d n S hn anchor w.B hS p
    let read := fun core : P043RotationOutgoingCapSource.CapCore x d n S hS hAb anchor hn w 1 =>
      tangent x d S hS hAb anchor (𝓡 4) C cv core p v
    let f0 := P043RotationOutgoingCapCutoff.f x d n S hn anchor w.B hS p
    let g0 := P043RotationOutgoingCapCutoff.g x d n S hn anchor w.B hS p
    p053_kernel_application (@addSquareReads (InitialFibre x d S hS hAb anchor)
      inferInstance inferInstance)
      [read c, read a, read b, read z, f0, g0, hCircle, hSum, hG p v, hF p v]
  p053_kernel_application (P043RotationPartialCopy.core_eq_of_tangent_eq
    x d S hS hAb anchor (𝓡 4) C cv (q := 1)) [c, z, he]

end CapReads

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationCapDiagonals

end
end SourceAssemblyPart1

end P043SourceWholeInverseAssemblyPart1
end K036ReusedSlice0
