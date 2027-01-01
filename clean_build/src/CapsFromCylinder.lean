import NeckPieces
import LocalTargetBack
import CylinderToNativeCap
import GlobalTargetBack
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192
open Set Function Filter Topology Manifold
open scoped Topology Manifold ContDiff
namespace Knot036.Back
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint ASDSectors
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceActualCapSphereRegularity SourceCapFilledHausdorff
open Geometry.GG41Original Geometry.GG41Product Geometry.GG26CanonicalFibre
open GG40OutgoingAuxiliary Geometry.GG40OutgoingAuxiliary
open P037ActualNative P037OriginalFlat P039FlatSignedSource
open P037IncomingGeometry P037IncomingAuxiliary P043RotationNativeCoordinates
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) [NeZero n]
  (hS : S.GeometryConditions) (hAb : AbelianBoundary S) (anchor : Circle)
  (B : GG41OriginalSelection x d n S hn anchor) (D26 : GG26Data x d S hS hAb anchor)

set_option linter.unusedSectionVars false
set_option synthInstance.maxHeartbeats 300000
open P043CoreCapCylinderRefinementTarget Knot036.Atlas
namespace Incoming

local notation "CS" => P037IncomingShort.chartedSpace x d B.gamma B.gamma_pos B.gamma_lt_width.le
local notation "C0" => P037IncomingCalibration.charts x d B.gamma B.gamma_pos B.gamma_lt_width.le
local notation "cal" => P037IncomingOriented.calibration x d B.gamma B.gamma_pos B.gamma_lt_width.le
local notation "cv0" => P037IncomingShort.charts_cover x d B.gamma B.gamma_pos B.gamma_lt_width.le
local notation "g0" => P037IncomingMetric.nativeMetric x d n hn S anchor B hS
local notation "C" => P037OrientedGeometry.charts (𝓡 4) C0 cal
local notation "cv" => P037OrientedGeometry.charts_cover (𝓡 4) C0 cal cv0
local notation "L" => radialDiffeomorph x d B.gamma B.gamma_pos B.gamma_lt_width.le
local notation "base" => shortFiniteDiffeomorph x d B.gamma B.gamma_pos B.gamma_lt_width.le n
local notation "Dc" => P043IncomingPhysicalAtlas.cover x d n
local notation "gq" => P043IncomingPhysicalMetric.metric x d n hn S anchor B hS
local notation "CP" => P043IncomingPhysicalChannel.channel x d n hn S hS hAb anchor B D26
local notation "CN" => P039ActualCapChannel.Incoming.channel x d n hn S hS hAb anchor B
local notation "ZP" => P043IncomingCylinderChannel.channel x d n hn S hS hAb anchor B D26


variable (δ : ℝ)
local notation "NV" => CN δ
local notation "NU" => CP δ (-δ)
local notation "ZU" => ZP δ (-δ)
local notation "Zord" => P043NativeEnergyIntegration.targetTwo (ZU)
local notation "Nord" => P043NativeEnergyIntegration.targetTwo (NU)
local notation "oldZ" => P043RotationCylinderRefinementEnergy.Incoming.oldCore x d n hn S hS hAb anchor B D26
local notation "oldN" => NativeTargetJets.alternatingCoreToOrdered (NV).alternating2 ((NV).ordered 2)
local notation "gather" => P043CoreCapCylinderIncoming.toCap x d n S hn hS hAb anchor B

local notation "upN" => P043RotationIncomingEnergy.oldCore x d n hn S hS hAb anchor B D26
local notation "faith" => OrderedSigned x d S hS hAb anchor D26 (𝓡 4) C cv base

def postCap (s : (NV).TargetCore)
    (h₀ : letI := CS; (faith) s.1) (h₂ : letI := CS; (faith) ((oldN) s.2.val)) :
    (NU).TargetCore := by
  letI := CS
  k036_done Global.down x d S hS hAb anchor D26 (𝓡 4) C0 cal cv0 g0 L (fun _ _ => rfl) base Dc
    (P043CoreCapCylinderPhysicalSource.Incoming.radial_conjugacy x d n hn S anchor B) gq (fun _ _ _ => rfl) s h₀ h₂

theorem postCap_read (s : (NV).TargetCore)
    (h₀ : letI := CS; (faith) s.1) (h₂ : letI := CS; (faith) ((oldN) s.2.val)) :
    let p := postCap x d n hn S hS hAb anchor B D26 δ s h₀ h₂
    (upN) p.1 = s.1 ∧ (upN) ((Nord) p.2) = (oldN) s.2.val := by
  letI := CS
  k036_done Global.down_cancel x d S hS hAb anchor D26 (𝓡 4) C0 cal cv0 g0 L (fun _ _ => rfl) base Dc
    (P043CoreCapCylinderPhysicalSource.Incoming.radial_conjugacy x d n hn S anchor B) gq (fun _ _ _ => rfl) s h₀ h₂

theorem upN_injective (q : ℕ) : Function.Injective (@P043RotationIncomingEnergy.oldCore x d n hn S _ hS hAb anchor B D26 q) := by
  letI := CS
  k036_done Global.ordered_injective x d S hS hAb anchor D26 (𝓡 4) C0 cal cv0 L Dc q

local notation "bkn" => nativeBack x d n hn S hS hAb anchor B D26 δ
def fromCylinder (s : (ZU).TargetCore) : (NU).TargetCore :=
  postCap x d n hn S hS hAb anchor B D26 δ ((bkn) s) (back_zero_signed x d n hn S hS hAb anchor B D26 δ s) (back_two_signed x d n hn S hS hAb anchor B D26 δ s)

theorem fromCylinder_read (s : (ZU).TargetCore) :
    let p := fromCylinder x d n hn S hS hAb anchor B D26 δ s
    (upN) p.1 = runLinear ((gather) 0) ((oldZ) s.1) ∧
    (upN) ((Nord) p.2) = runLinear ((gather) 2) ((oldZ) ((Zord) s.2)) := by
  have hp := postCap_read x d n hn S hS hAb anchor B D26 δ ((bkn) s) (back_zero_signed x d n hn S hS hAb anchor B D26 δ s) (back_two_signed x d n hn S hS hAb anchor B D26 δ s)
  refine ⟨hp.1.trans (back_zero x d n hn S hS hAb anchor B D26 δ s),hp.2.trans (back_two x d n hn S hS hAb anchor B D26 δ s)⟩

#print axioms postCap
#print axioms postCap_read
#print axioms upN_injective
#print axioms fromCylinder
#print axioms fromCylinder_read
end Incoming
namespace Outgoing

local instance : T2Space (OutgoingBoundary x d n) := by
  letI := capFilled_t2Space x d n
  exact (outgoingBoundaryHomeomorph x d n (NeZero.pos n)).t2Space
local instance : ChartedSpace BoundaryCoord (OutgoingBoundary x d n) :=
  outgoingBoundaryChartedSpace x d n (NeZero.pos n)
local notation "CS" => P037OutgoingAtlas.chartedSpace x d n hn S anchor B
local notation "N" => ActualOutgoingAuxiliaryNativeCap x d n hn
local instance : T2Space N := outgoingNativeAuxiliary_hausdorff x d n hn
local instance : T2Space (ActualOutgoingAuxiliaryPhysicalCap x d) := outgoingAuxiliary_hausdorff x d
local notation "C" => P043OutgoingPhysical.oldCharts x d n hn S anchor B hS
local notation "cv" => P043OutgoingPhysical.oldCharts_cover x d n hn S anchor B hS
local notation "base" => outgoingCapFiniteDiffeomorph x d S hS anchor hn B
local notation "h0c" => P043OutgoingPhysical.base_zero x d n hn S anchor B hS
local notation "hac" => P043OutgoingPhysical.base_add x d n hn S anchor B hS
local notation "htc" => P043OutgoingPhysical.base_orbit_type x d n hn S anchor B hS
local notation "Dc" => P043OutgoingPhysical.coverData x d n hn S anchor B hS
local notation "g0" => P037OutgoingOriented.nativeMetric x d n hn S anchor B hS
local notation "gq" => P043OutgoingPhysical.metric x d n hn S anchor B hS
local notation "CP" => P043OutgoingPhysical.channel x d n hn S hS hAb anchor B D26
local notation "CN" => P039ActualCapChannel.Outgoing.channel x d n hn S hS hAb anchor B
local notation "ZP" => P043OutgoingCylinderChannel.channel x d n hn S hS hAb anchor B D26


variable (δ : ℝ)
local notation "NV" => CN δ
local notation "NU" => CP δ (-δ)
local notation "ZU" => ZP δ (-δ)
local notation "Zord" => P043NativeEnergyIntegration.targetTwo (ZU)
local notation "Nord" => P043NativeEnergyIntegration.targetTwo (NU)
local notation "oldZ" => P043RotationCylinderRefinementEnergy.Outgoing.oldCore x d n hn S hS hAb anchor B D26
local notation "oldN" => NativeTargetJets.alternatingCoreToOrdered (NV).alternating2 ((NV).ordered 2)
local notation "gather" => P043CoreCapCylinderOutgoing.toCap x d n S hn hS hAb anchor B

local notation "upN" => P043RotationOutgoingRefinementEnergy.oldCore x d n hn S hS hAb anchor B D26
local notation "faith" => OrderedSigned x d S hS hAb anchor D26 (𝓡 4) C cv base

def postCap (s : (NV).TargetCore)
    (h₀ : letI := CS; (faith) s.1) (h₂ : letI := CS; (faith) ((oldN) s.2.val)) :
    (NU).TargetCore := by
  letI := CS
  k036_done downTarget x d S hS hAb anchor D26 (𝓡 4) C cv base h0c hac htc Dc g0 gq (fun _ _ => rfl) s h₀ h₂

theorem postCap_read (s : (NV).TargetCore)
    (h₀ : letI := CS; (faith) s.1) (h₂ : letI := CS; (faith) ((oldN) s.2.val)) :
    let p := postCap x d n hn S hS hAb anchor B D26 δ s h₀ h₂
    (upN) p.1 = s.1 ∧ (upN) ((Nord) p.2) = (oldN) s.2.val := by
  letI := CS
  k036_done Local.down_target_cancel x d S hS hAb anchor D26 (𝓡 4) C cv base h0c hac htc Dc g0 gq (fun _ _ => rfl) s h₀ h₂

theorem upN_injective (q : ℕ) : Function.Injective (@P043RotationOutgoingRefinementEnergy.oldCore x d n hn S _ hS hAb anchor B D26 q) := by
  letI := CS
  k036_done Local.ordered_injective x d S hS hAb anchor D26 (𝓡 4) C cv base h0c hac htc Dc q

local notation "bkn" => nativeBack x d n hn S hS hAb anchor B D26 δ
def fromCylinder (s : (ZU).TargetCore) : (NU).TargetCore :=
  postCap x d n hn S hS hAb anchor B D26 δ ((bkn) s) (back_zero_signed x d n hn S hS hAb anchor B D26 δ s) (back_two_signed x d n hn S hS hAb anchor B D26 δ s)

theorem fromCylinder_read (s : (ZU).TargetCore) :
    let p := fromCylinder x d n hn S hS hAb anchor B D26 δ s
    (upN) p.1 = runLinear ((gather) 0) ((oldZ) s.1) ∧
    (upN) ((Nord) p.2) = runLinear ((gather) 2) ((oldZ) ((Zord) s.2)) := by
  have hp := postCap_read x d n hn S hS hAb anchor B D26 δ ((bkn) s) (back_zero_signed x d n hn S hS hAb anchor B D26 δ s) (back_two_signed x d n hn S hS hAb anchor B D26 δ s)
  refine ⟨hp.1.trans (back_zero x d n hn S hS hAb anchor B D26 δ s),hp.2.trans (back_two x d n hn S hS hAb anchor B D26 δ s)⟩

#print axioms postCap
#print axioms postCap_read
#print axioms upN_injective
#print axioms fromCylinder
#print axioms fromCylinder_read
end Outgoing
end Knot036.Back
end
