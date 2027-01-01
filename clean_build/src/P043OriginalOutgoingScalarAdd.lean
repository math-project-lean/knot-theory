import P053KernelApplication
import P043OriginalProductCores
import P053N12OriginalActualChannels
import P043CoreCapCylinderPhysicalTarget
import P043CapOutgoingFieldRead
import P043SourceCapsAssembly
import P043N04OriginalTargetLinearityPrefixAssembly
import P043OriginalOutgoingPhysicalForward
import P043OriginalIncomingPhysicalTarget
import P043N04CapTargetAssembly
import P043N04OriginalTargetFieldProofAssembly

set_option linter.unusedSectionVars false

/-! Original rank-zero quotient-cap scalar map, fixed independently of the actual
TargetCore product. Both laws compose the original oldCore and ordered suppliers;
the actual TargetCore, weights, sourceSection and full scalar readback remain
obligations of the consuming N04 field module. -/

set_option maxErrors 1
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 180000
set_option synthInstance.maxHeartbeats 300000
set_option maxRecDepth 8192
open Set Function Manifold
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043TargetOriginalScalarLinearity
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint
open ASDNormalConventions ASDCharacteristicNumbers
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceOpenCollarGluing
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment SourceActualIncomingUnknotCollar001
open Geometry.GG02 Geometry.GG02.Outgoing809 Geometry.GG02.NormalizedFamily809
open Geometry.GG26CanonicalFibre GG40OutgoingAuxiliary Geometry.GG40OutgoingAuxiliary
open P037OriginalFlat P037ActualNative P043RotationOutgoingPhysicalSource
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S) (anchor : Circle) (hn : 0<n)
  (w : P037SameWitness.Paired x d n S hn anchor) (D26 : GG26Data x d S hS hAb anchor)
local notation "N" => ActualOutgoingAuxiliaryNativeCap x d n hn
local notation "CS" => P037OutgoingAtlas.chartedSpace x d n hn S anchor w.B
local notation "V" => InitialFibre x d S hS hAb anchor
local instance : NormedAddCommGroup V := P043InitialFibreInstances.normed x d S hS hAb anchor
local instance : InnerProductSpace ℝ V := P043InitialFibreInstances.inner x d S hS hAb anchor
local instance : T2Space N := outgoingNativeAuxiliary_hausdorff x d n hn
local notation "C" => P043OutgoingPhysical.oldCharts x d n hn S anchor w.B hS
local notation "cover" => P043OutgoingPhysical.oldCharts_cover x d n hn S anchor w.B hS
local notation "Cs" => P043OutgoingPhysical.charts x d n hn S anchor w.B hS
local notation "D" => P043OutgoingPhysical.coverData x d n hn S anchor w.B hS
local notation "G" => outgoingCapFiniteDiffeomorph x d S hS anchor hn w.B
local notation "zeroLaw" => P043OutgoingPhysical.base_zero x d n hn S anchor w.B hS
local notation "addLaw" => P043OutgoingPhysical.base_add x d n hn S anchor w.B hS
local notation "orbitLaw" => P043OutgoingPhysical.base_orbit_type x d n hn S anchor w.B hS


local notation "OldScalarCore" =>
  QuotientCapCore x d n S hS hAb anchor hn w D26 0
local notation "param" => P043RotationOutgoingCapParameter.parameter x d n hn S anchor w.B hS
local notation "readScalar" => P043RotationOutgoingTensorSource.scalar
  x d n S hS hAb anchor hn w

set_option maxHeartbeats 1800000 in
theorem old_scalar_add (s t : OldScalarCore) (q : actual962FullPiece x d n) (z : E4) :
    readScalar (oldCore (r := 0) x d n S hS hAb anchor hn w D26 (s+t)) q z =
      readScalar (oldCore (r := 0) x d n S hS hAb anchor hn w D26 s) q z +
        readScalar (oldCore (r := 0) x d n S hS hAb anchor hn w D26 t) q z := by
  letI := CS
  let hCore := P043RotationCapSourceLinearity.oldCore_add (r := 0)
    x d n S hS hAb anchor hn w D26 s t
  let f := oldCore (r := 0) x d n S hS hAb anchor hn w D26
  let g := fun a : P043RotationOutgoingCapSource.CapCore x d n S hS hAb anchor hn w 0 =>
    P043RotationOutgoingTensorSource.scalar x d n S hS hAb anchor hn w a q z
  let hCap := congrArg g hCore
  let hNative := congrArg (fun T : NativeOrdered 4 0 AdjointModel=>T Fin.elim0)
    (P043RotationNativeSourceLinearity.ordered_add x d S hS hAb anchor (𝓡 4) C cover
      (param q) (oldCore (r := 0) x d n S hS hAb anchor hn w D26 s)
      (oldCore (r := 0) x d n S hS hAb anchor hn w D26 t) z)
  p053_kernel_application (@Eq.trans AdjointModel
    (g (f (s+t))) (g (f s+f t)) (g (f s)+g (f t))) [hCap,hNative]

#print axioms old_scalar_add

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043TargetOriginalScalarLinearity
end
