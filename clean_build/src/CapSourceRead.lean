import K036OutgoingMixed
import CapSupport

/-! Literal rank-one readback of the two actual cap-to-cylinder source maps. -/
noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 260000

open scoped Topology ContDiff Manifold

namespace Knot036.Back

open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapFilledHausdorff
open Geometry.GG41Original Geometry.GG41Product Geometry.GG26CanonicalFibre
open GG40OutgoingAuxiliary Geometry.GG40OutgoingAuxiliary
open Knot036.Atlas

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) [NeZero n] (hS : S.GeometryConditions)
  (hAb : AbelianBoundary S) (anchor : Circle) (B : GG41OriginalSelection x d n S hn anchor)
  (D26 : GG26Data x d S hS hAb anchor) (δ : ℝ)

namespace Incoming

local notation "NU" => P043IncomingPhysicalChannel.channel x d n hn S hS hAb anchor B D26 δ (-δ)
local notation "K" => P043CoreCapCylinderPhysicalSource.Incoming.toCylinder
  x d n hn S hS hAb anchor B D26 δ (-δ) δ (-δ)
local notation "oldN" => P043RotationIncomingEnergy.oldCore x d n hn S hS hAb anchor B D26
local notation "oldZ" => P043RotationCylinderRefinementEnergy.Incoming.oldCore
  x d n hn S hS hAb anchor B D26
local notation "scatter" => P043CoreCapCylinderIncoming.toCylinder x d n S hn hS hAb anchor B


/-- Read the incoming physical source column in the original positive-cover ordered cores. -/
theorem toCylinder_source_read (s : (NU).SourceCore) :
    let z := runLinear K s
    oldZ z = runLinear (scatter 1) (oldN s) := by
  letI := P037IncomingShort.chartedSpace x d B.gamma B.gamma_pos B.gamma_lt_width.le
  k036_done P043GlobalCapCylinderPhysicalReadback.Incoming.forward_old
    x d n hn S hS hAb anchor B D26 δ (-δ) δ (-δ) s

#print axioms toCylinder_source_read

end Incoming

namespace Outgoing

local instance : T2Space (OutgoingBoundary x d n) := by
  letI := capFilled_t2Space x d n
  exact (outgoingBoundaryHomeomorph x d n (NeZero.pos n)).t2Space
local instance : ChartedSpace BoundaryCoord (OutgoingBoundary x d n) :=
  outgoingBoundaryChartedSpace x d n (NeZero.pos n)
local instance : T2Space (ActualOutgoingAuxiliaryNativeCap x d n hn) :=
  outgoingNativeAuxiliary_hausdorff x d n hn
local instance : T2Space (ActualOutgoingAuxiliaryPhysicalCap x d) :=
  outgoingAuxiliary_hausdorff x d

local notation "NU" => P043OutgoingPhysical.channel x d n hn S hS hAb anchor B D26 δ (-δ)
local notation "K" => P043CoreCapCylinderPhysicalSource.Outgoing.toCylinder
  x d n hn S hS hAb anchor B D26 δ (-δ) δ (-δ)
local notation "oldN" => P043RotationOutgoingRefinementEnergy.oldCore x d n hn S hS hAb anchor B D26
local notation "oldZ" => P043RotationCylinderRefinementEnergy.Outgoing.oldCore
  x d n hn S hS hAb anchor B D26
local notation "scatter" => P043CoreCapCylinderOutgoing.toCylinder x d n S hn hS hAb anchor B


/-- Read the outgoing physical source column in the original positive-cover ordered cores. -/
theorem toCylinder_source_read (s : (NU).SourceCore) :
    let z := runLinear K s
    oldZ z = runLinear (scatter 1) (oldN s) := by
  letI := P037OutgoingAtlas.chartedSpace x d n hn S anchor B
  k036_done P043GlobalCapCylinderPhysicalReadback.Outgoing.forward_old
    x d n hn S hS hAb anchor B D26 δ (-δ) δ (-δ) s

#print axioms toCylinder_source_read

end Outgoing


end Knot036.Back
end
