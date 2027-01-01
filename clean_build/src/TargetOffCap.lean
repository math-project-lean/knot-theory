import AlignedCore
import CylinderTailValues
import K036OutgoingMixed
import CapSupport
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 9800
set_option maxHeartbeats 1350000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
open Set Function Filter Manifold
open scoped Topology ContDiff Manifold
namespace Knot036.Atlas
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open P037OriginalFlat P037ActualNative P037NativeAtlas P037ProductCalibration
open Geometry.GG41Original Geometry.GG41Product NativeCompactCore
open KnotHolonomy.ContractRevision20261109 SourceActualCapSphereRegularity
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.Dots.SharedGeometry

open Geometry.GG41ProductMeasure
open KnotHolonomy.Dots.Development.ImmersedCobordism
universe u

open P053E29Cap
open SourceEndpointContracts
open KnotHolonomy.FullContracts20261013.EndpointIndexContracts
open scoped P053E29Cap
set_option synthInstance.maxHeartbeats 300000
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n] (hn : 0 < n)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : AbelianBoundary S) (anchor : Circle)
  (G : GG41OriginalSelection x d n S hn anchor)
  (D26 : GG26Data x d S hS hAb anchor)
local instance : ChartedSpace BoundaryCoord (OutgoingBoundary x d n) :=
  outgoingBoundaryChartedSpace x d n (NeZero.pos n)
local notation "Col" => InitialFibre x d S hS hAb anchor


open P036OriginalTargetDensity P043NativeChannelCores
open P037OrientedCharts
open P043RotationRestrictedCore SourceCapFilledHausdorff
local instance : T2Space (OutgoingBoundary x d n) := by
  letI := capFilled_t2Space x d n
  exact (outgoingBoundaryHomeomorph x d n (NeZero.pos n)).t2Space

open P053N12OriginalChannelDifferential
open scoped RealInnerProductSpace InnerProductSpace

open P037IncomingAuxiliary P037IncomingGeometry P039FlatSignedSource P043RotationNativeCoordinates
open SourceCapBranchedCarrier SourceCapFilledChartedSpace

namespace Incoming
local notation "Raw[" j "]" => P053E29Cap.Core x d S hS hAb anchor D26 hn G .incomingCylinder j
variable (γ δ : ℝ)

local notation "newC" => P043IncomingCylinderAtlas.charts n
local notation "Ix" => P043IncomingCylinderAtlas.ChartIndex
local notation "C" => P043IncomingCylinderChannel.channel x d n hn S hS hAb anchor G D26 δ (-δ)


local notation "CS" => P037IncomingShort.chartedSpace x d G.gamma G.gamma_pos G.gamma_lt_width.le
local notation "N₀" => P037IncomingCalibration.charts x d G.gamma G.gamma_pos G.gamma_lt_width.le
local notation "cal" => P037IncomingOriented.calibration x d G.gamma G.gamma_pos G.gamma_lt_width.le
local notation "NC" => P037OrientedGeometry.charts (𝓡 4) N₀ cal
local notation "ncv" => P037OrientedGeometry.charts_cover (𝓡 4) N₀ cal
  (P037IncomingShort.charts_cover x d G.gamma G.gamma_pos G.gamma_lt_width.le)
local notation "base" => shortFiniteDiffeomorph x d G.gamma G.gamma_pos G.gamma_lt_width.le n

local notation "toZ" => P043CoreCapCylinderIncoming.toCylinder x d n S hn hS hAb anchor G
local notation "cap" => P043IncomingPhysicalChannel.channel x d n hn S hS hAb anchor G D26 δ (-δ)
local notation "M₀" => 2 + 2 * G.gamma / 3
local notation "Zq" => P043CoreCapCylinderIncoming.CylinderCore x d n S hS hAb anchor
local notation "Nq" => P043CoreCapCylinderIncoming.CapCore x d n S hn hS hAb anchor G
local notation "QZ" => P043RotationCylinderRefinementEnergy.Incoming.QuotientCore x d n hn S hS hAb anchor G D26
local notation "back" => P043RotationCylinderRefinementEnergy.Incoming.oldCore x d n hn S hS hAb anchor G D26
local notation "backN" => P043RotationIncomingEnergy.oldCore x d n hn S hS hAb anchor G D26

local notation "TZ" => P043CoreCapCylinderPhysicalTarget.Incoming.toCylinder x d n hn S hS hAb anchor G D26 δ (-δ) δ (-δ)
local notation "Ij" => P043CoreCapCylinderSignedTransport.signedInclusion_injective x d S hS hAb
  anchor D26 (𝓡 4) (NC) (ncv) (base)

theorem returned_low (q : ℕ) (s : (Nq) q) (t : (QZ) q)
    (ht : (back) t = runLinear ((toZ) q) s) (i : Ix) (z : NativeE 4)
    (hi : z ∈ ((newC) i).target) (hz : (M₀) < stamp i z) :
    t.val i z = 0 := by
  have h := old_read x d n hn S hS hAb anchor G D26 q t i z hi
  have he := congrArg (fun a : (Zq) q => a.val i.1 z) ht
  have hf := copy_to_high x d n hn S hS hAb anchor G q s i.1 z hi.1 hz.le
  k036_done h.symm.trans (he.trans hf)

theorem target_low (s : (cap).TargetCore) (i : Ix) (z : NativeE 4)
    (hi : z ∈ ((newC) i).target) (hz : (M₀) < stamp i z) :
    (runLinear (TZ) s).1.val i z = 0 ∧ (runLinear (TZ) s).2.val.val i z = 0 := by
  letI := CS
  have h := P043GlobalCapCylinderTargetReadback.Incoming.forward_scalar x d n hn S hS hAb anchor G D26 δ (-δ) δ (-δ) s
  have he := P043GlobalCapCylinderTargetReadback.Incoming.forward_two x d n hn S hS hAb anchor G D26 δ (-δ) δ (-δ) s
  constructor
  · k036_done returned_low x d n hn S hS hAb anchor G D26 0 ((backN) s.1) (runLinear (TZ) s).1 h i z hi hz
  have ht := returned_low x d n hn S hS hAb anchor G D26 2
    ((backN) (P043NativeEnergyIntegration.targetTwo (cap) s.2))
    (P043NativeEnergyIntegration.targetTwo (C) (runLinear (TZ) s).2) he i z hi hz
  apply ContinuousAlternatingMap.ext
  intro v
  k036_done congrArg (fun a : NativeOrdered 4 2 (Col) => a v) ht

#print axioms returned_low
#print axioms target_low

end Incoming
namespace Outgoing
local notation "Raw[" j "]" => P053E29Cap.Core x d S hS hAb anchor D26 hn G .outgoingCylinder j
variable (γ δ : ℝ)

local notation "newC" => P043OutgoingCylinderAtlas.charts x d n hn
local notation "Ix" => P043OutgoingCylinderAtlas.ChartIndex x d n hn
local notation "C" => P043OutgoingCylinderChannel.channel x d n hn S hS hAb anchor G D26 δ (-δ)


local instance : ChartedSpace (EuclideanHalfSpace 4) (CapFilledCarrier x d n) :=
  capFilledChartedSpace x d n (NeZero.pos n)
local instance : T2Space (GG40OutgoingAuxiliary.ActualOutgoingAuxiliaryNativeCap x d n hn) :=
  GG40OutgoingAuxiliary.outgoingNativeAuxiliary_hausdorff x d n hn
local notation "CS" => P037OutgoingAtlas.chartedSpace x d n hn S anchor G
local notation "NC" => P043OutgoingPhysical.oldCharts x d n hn S anchor G hS
local notation "ncv" => P043OutgoingPhysical.oldCharts_cover x d n hn S anchor G hS
local notation "base" => outgoingCapFiniteDiffeomorph x d S hS anchor hn G

local notation "toZ" => P043CoreCapCylinderOutgoing.toCylinder x d n S hn hS hAb anchor G
local notation "cap" => P043OutgoingPhysical.channel x d n hn S hS hAb anchor G D26 δ (-δ)
local notation "M₀" => 2 + 2 * G.gamma / 3
local notation "Zq" => P043CoreCapCylinderOutgoing.CylinderCore x d n S hn hS hAb anchor
local notation "Nq" => P043CoreCapCylinderOutgoing.CapCore x d n S hn hS hAb anchor G
local notation "QZ" => P043RotationCylinderRefinementEnergy.Outgoing.QuotientCore x d n hn S hS hAb anchor G D26
local notation "back" => P043RotationCylinderRefinementEnergy.Outgoing.oldCore x d n hn S hS hAb anchor G D26
local notation "backN" => P043RotationOutgoingRefinementEnergy.oldCore x d n hn S hS hAb anchor G D26

local notation "TZ" => P043CoreCapCylinderPhysicalTarget.Outgoing.toCylinder x d n hn S hS hAb anchor G D26 δ (-δ) δ (-δ)
local notation "Ij" => P043CoreCapCylinderSignedTransport.signedInclusion_injective x d S hS hAb
  anchor D26 (𝓡 4) (NC) (ncv) (base)

theorem returned_low (q : ℕ) (s : (Nq) q) (t : (QZ) q)
    (ht : (back) t = runLinear ((toZ) q) s) (i : Ix) (z : NativeE 4)
    (hi : z ∈ ((newC) i).target) (hz : (M₀) < stamp x d n hn i z) :
    t.val i z = 0 := by
  have h := old_read x d n hn S hS hAb anchor G D26 q t i z hi
  have he := congrArg (fun a : (Zq) q => a.val i.1 z) ht
  have hf := copy_to_high x d n hn S hS hAb anchor G q s i.1 z hi.1 hz.le
  k036_done h.symm.trans (he.trans hf)

theorem target_low (s : (cap).TargetCore) (i : Ix) (z : NativeE 4)
    (hi : z ∈ ((newC) i).target) (hz : (M₀) < stamp x d n hn i z) :
    (runLinear (TZ) s).1.val i z = 0 ∧ (runLinear (TZ) s).2.val.val i z = 0 := by
  letI := CS
  have h := P043GlobalCapCylinderTargetReadback.Outgoing.forward_scalar x d n hn S hS hAb anchor G D26 δ (-δ) δ (-δ) s
  have he := P043GlobalCapCylinderTargetReadback.Outgoing.forward_two x d n hn S hS hAb anchor G D26 δ (-δ) δ (-δ) s
  constructor
  · k036_done returned_low x d n hn S hS hAb anchor G D26 0 ((backN) s.1) (runLinear (TZ) s).1 h i z hi hz
  have ht := returned_low x d n hn S hS hAb anchor G D26 2
    ((backN) (P043NativeEnergyIntegration.targetTwo (cap) s.2))
    (P043NativeEnergyIntegration.targetTwo (C) (runLinear (TZ) s).2) he i z hi hz
  apply ContinuousAlternatingMap.ext
  intro v
  k036_done congrArg (fun a : NativeOrdered 4 2 (Col) => a v) ht

#print axioms returned_low
#print axioms target_low

end Outgoing
end Knot036.Atlas
end
