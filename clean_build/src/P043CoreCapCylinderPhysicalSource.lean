import P043CoreCapCylinderIncoming
import P043CoreCapCylinderOutgoing
import P043RotationGlobalSignedCore
import P043RotationRestrictedSigned
import P043RotationLocalSignedCore
import P043IncomingPhysicalChannel
import P043OutgoingPhysicalChannel
import P043IncomingCylinderChannel
import P043OutgoingCylinderChannel


/-! Actual cap/cylinder SOURCE maps on the literal N01 physical channels.
The full positive-cover maps are passed through the already proved signed
finite-quotient equivalences; no channel or receiver type is substituted. -/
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

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043CoreCapCylinderPhysicalSource
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint ASDSectors
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceActualCapSphereRegularity SourceCapFilledHausdorff
open Geometry.GG41Original Geometry.GG41Product Geometry.GG26CanonicalFibre
open GG40OutgoingAuxiliary Geometry.GG40OutgoingAuxiliary
open P037ActualNative P037OriginalFlat P039FlatSignedSource
open P037IncomingGeometry P037IncomingAuxiliary P037IncomingDeckOrientation

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) [NeZero n]
  (hS : S.GeometryConditions) (hAb : AbelianBoundary S) (anchor : Circle)
  (B : GG41OriginalSelection x d n S hn anchor) (D26 : GG26Data x d S hS hAb anchor)

namespace Incoming
local notation "CS" => P037IncomingShort.chartedSpace x d B.gamma B.gamma_pos B.gamma_lt_width.le
local notation "C0" => P037IncomingCalibration.charts x d B.gamma B.gamma_pos B.gamma_lt_width.le
local notation "cal" => P037IncomingOriented.calibration x d B.gamma B.gamma_pos B.gamma_lt_width.le
local notation "C" => P037OrientedGeometry.charts (𝓡 4) C0 cal
local notation "cv" => P037OrientedGeometry.charts_cover (𝓡 4) C0 cal
  (P037IncomingShort.charts_cover x d B.gamma B.gamma_pos B.gamma_lt_width.le)
local notation "L" => radialDiffeomorph x d B.gamma B.gamma_pos B.gamma_lt_width.le
local notation "base" => shortFiniteDiffeomorph x d B.gamma B.gamma_pos B.gamma_lt_width.le n
local notation "Dc" => P043IncomingPhysicalAtlas.cover x d n
local notation "Z" => P043IncomingCylinderAtlas.oldCharts
local notation "zcv" => P043IncomingCylinderAtlas.oldCharts_cover
local notation "G" => incomingCylinderFiniteDiffeomorph n
local notation "Zs" => P043IncomingCylinderAtlas.charts n
local notation "Dz" => P043IncomingCylinderAtlas.coverData n x d B.gamma B.gamma_pos B.gamma_lt_width.le

theorem radial_conjugacy (k : ZMod n) (z : NativeE 4) : letI := CS;
    (L).symm ((Dc).deck k z)=base k ((L).symm z) := by
  letI := CS
  change (L).symm (originalLinearAction n k z)=base k ((L).symm z)
  apply (L).injective
  change L ((L).symm (originalLinearAction n k z))=L (base k ((L).symm z))
  calc
    _ = originalLinearAction n k z := (L).apply_symm_apply _
    _ = originalLinearAction n k (L ((L).symm z)) :=
      congrArg (originalLinearAction n k) ((L).apply_symm_apply z).symm
    _ = _ := (originalLinearAction_conjugacy x d B.gamma B.gamma_pos
      B.gamma_lt_width.le n k ((L).symm z)).symm


def capEquivalence (delta mu : ℝ) :
    P039ActualSignedCapSource.Incoming.Core x d n hn S hS hAb anchor B D26 ≃ₗ[ℝ]
    (P043IncomingPhysicalChannel.channel x d n hn S hS hAb anchor B D26 delta mu).SourceCore := by
  letI := CS
  exact P043RotationGlobalSignedCore.equivalence x d S hS hAb anchor D26 (𝓡 4) C cv base L Dc
    (radial_conjugacy x d n hn S anchor B)


def cylinderEquivalence (delta mu : ℝ) :
    P043CoreCapCylinderIncoming.SignedCylinderCore x d n S hS hAb anchor D26 ≃ₗ[ℝ]
    (P043IncomingCylinderChannel.channel x d n hn S hS hAb anchor B D26 delta mu).SourceCore :=
  (P043RotationRestrictedCore.signedEquivalence x d S hS hAb anchor D26 SphereTimeModel Z zcv G
    (P043PhysicalCylinderProjection.Incoming.action_zero n)
    (P043PhysicalCylinderProjection.Incoming.action_add n)
    (P043PhysicalCylinderProjection.Incoming.orbit_type n)).trans
      (P043RotationLocalSignedCore.equivalence x d S hS hAb anchor D26 SphereTimeModel Zs G Dz)


def toCylinder (capDelta capMu cylinderDelta cylinderMu : ℝ) :
    (P043IncomingPhysicalChannel.channel x d n hn S hS hAb anchor B D26 capDelta capMu).SourceCore →ₗ[ℝ]
    (P043IncomingCylinderChannel.channel x d n hn S hS hAb anchor B D26 cylinderDelta cylinderMu).SourceCore :=
  (cylinderEquivalence x d n hn S hS hAb anchor B D26 cylinderDelta cylinderMu).toLinearMap.comp
    ((P043CoreCapCylinderIncoming.signedToCylinder x d n S hn hS hAb anchor B D26).comp
      (capEquivalence x d n hn S hS hAb anchor B D26 capDelta capMu).symm.toLinearMap)


def toCap (capDelta capMu cylinderDelta cylinderMu : ℝ) :
    (P043IncomingCylinderChannel.channel x d n hn S hS hAb anchor B D26 cylinderDelta cylinderMu).SourceCore →ₗ[ℝ]
    (P043IncomingPhysicalChannel.channel x d n hn S hS hAb anchor B D26 capDelta capMu).SourceCore :=
  (capEquivalence x d n hn S hS hAb anchor B D26 capDelta capMu).toLinearMap.comp
    ((P043CoreCapCylinderIncoming.signedToCap x d n S hn hS hAb anchor B D26).comp
      (cylinderEquivalence x d n hn S hS hAb anchor B D26 cylinderDelta cylinderMu).symm.toLinearMap)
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
local notation "C" => P043OutgoingPhysical.oldCharts x d n hn S anchor B hS
local notation "cv" => P043OutgoingPhysical.oldCharts_cover x d n hn S anchor B hS
local notation "Cs" => P043OutgoingPhysical.charts x d n hn S anchor B hS
local notation "Dc" => P043OutgoingPhysical.coverData x d n hn S anchor B hS
local notation "base" => outgoingCapFiniteDiffeomorph x d S hS anchor hn B
local notation "Z" => P043OutgoingCylinderAtlas.oldCharts x d n hn
local notation "zcv" => P043OutgoingCylinderAtlas.oldCharts_cover x d n hn
local notation "G" => outgoingCylinderFiniteDiffeomorph x d n hn
local notation "Zs" => P043OutgoingCylinderAtlas.charts x d n hn
local notation "Dz" => P043OutgoingCylinderAtlas.coverData x d n hn S hS anchor B


def capEquivalence (delta mu : ℝ) :
    P039ActualSignedCapSource.Outgoing.Core x d n hn S hS hAb anchor B D26 ≃ₗ[ℝ]
    (P043OutgoingPhysical.channel x d n hn S hS hAb anchor B D26 delta mu).SourceCore := by
  letI := CS
  exact (P043RotationRestrictedCore.signedEquivalence x d S hS hAb anchor D26 (𝓡 4) C cv base
    (P043OutgoingPhysical.base_zero x d n hn S anchor B hS)
    (P043OutgoingPhysical.base_add x d n hn S anchor B hS)
    (P043OutgoingPhysical.base_orbit_type x d n hn S anchor B hS)).trans
      (P043RotationLocalSignedCore.equivalence x d S hS hAb anchor D26 (𝓡 4) Cs base Dc)


def cylinderEquivalence (delta mu : ℝ) :
    P043CoreCapCylinderOutgoing.SignedCylinderCore x d n S hn hS hAb anchor D26 ≃ₗ[ℝ]
    (P043OutgoingCylinderChannel.channel x d n hn S hS hAb anchor B D26 delta mu).SourceCore :=
  (P043RotationRestrictedCore.signedEquivalence x d S hS hAb anchor D26 OutgoingNativeProductModel Z zcv G
    (P043PhysicalCylinderProjection.Outgoing.action_zero x d n hn)
    (P043PhysicalCylinderProjection.Outgoing.action_add x d n hn)
    (P043PhysicalCylinderProjection.Outgoing.orbit_type x d n hn)).trans
      (P043RotationLocalSignedCore.equivalence x d S hS hAb anchor D26 OutgoingNativeProductModel Zs G Dz)


def toCylinder (capDelta capMu cylinderDelta cylinderMu : ℝ) :
    (P043OutgoingPhysical.channel x d n hn S hS hAb anchor B D26 capDelta capMu).SourceCore →ₗ[ℝ]
    (P043OutgoingCylinderChannel.channel x d n hn S hS hAb anchor B D26 cylinderDelta cylinderMu).SourceCore :=
  (cylinderEquivalence x d n hn S hS hAb anchor B D26 cylinderDelta cylinderMu).toLinearMap.comp
    ((P043CoreCapCylinderOutgoing.signedToCylinder x d n S hn hS hAb anchor B D26).comp
      (capEquivalence x d n hn S hS hAb anchor B D26 capDelta capMu).symm.toLinearMap)


def toCap (capDelta capMu cylinderDelta cylinderMu : ℝ) :
    (P043OutgoingCylinderChannel.channel x d n hn S hS hAb anchor B D26 cylinderDelta cylinderMu).SourceCore →ₗ[ℝ]
    (P043OutgoingPhysical.channel x d n hn S hS hAb anchor B D26 capDelta capMu).SourceCore :=
  (capEquivalence x d n hn S hS hAb anchor B D26 capDelta capMu).toLinearMap.comp
    ((P043CoreCapCylinderOutgoing.signedToCap x d n S hn hS hAb anchor B D26).comp
      (cylinderEquivalence x d n hn S hS hAb anchor B D26 cylinderDelta cylinderMu).symm.toLinearMap)
end Outgoing

#print axioms Incoming.toCylinder
#print axioms Incoming.toCap
#print axioms Outgoing.toCylinder
#print axioms Outgoing.toCap
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043CoreCapCylinderPhysicalSource
