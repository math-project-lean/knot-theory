import P043CoreCapCylinderSourceReadbacks

/-! The original incoming physical cap field read under its actual radial signed lift. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 300000
set_option maxRecDepth 8192
open Set Function Filter Topology Manifold
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043CoreCapCylinderRoundtrip
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDSectors ASDAdjoint
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapFilledHausdorff
open Geometry.GG41Original Geometry.GG41Product Geometry.GG26CanonicalFibre
open GG40OutgoingAuxiliary Geometry.GG40OutgoingAuxiliary
open P037OriginalFlat P037NativeAtlas P037ActualNative P037IncomingAuxiliary P037IncomingGeometry
open P039FlatSignedSource P043RotationNativeCoordinates P043RotationPartialCopy
open P043RotationPhysicalCutoff
open KnotHolonomy.ContractRevision20261109.SourceActualCapSphereRegularity (SphereTimeModel)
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
local notation "base" => shortFiniteDiffeomorph x d B.gamma B.gamma_pos B.gamma_lt_width.le n
local notation "Z" => P043IncomingCylinderAtlas.oldCharts
local notation "zcv" => P043IncomingCylinderAtlas.oldCharts_cover
local notation "G" => incomingCylinderFiniteDiffeomorph n
local notation "F" => P043RotationIncomingCylinderPosting.toCap x d n S hn anchor B
local notation "fN" => P043RotationIncomingCapCutoff.f x d n S hn anchor B
local notation "fZ" => fIncoming x d n S hn anchor B
local notation "incN" => signedInclusion x d S hS hAb anchor D26 (𝓡 4) C cv base
local notation "incZ" => signedInclusion x d S hS hAb anchor D26 SphereTimeModel Z zcv G
local notation "signedC" => P039ActualSignedCapSource.Incoming.Core x d n hn S hS hAb anchor B D26
local notation "signedZ" => P043CoreCapCylinderIncoming.SignedCylinderCore x d n S hS hAb anchor D26

variable (dc mc dz mz : ℝ)
local notation "EC" => P043CoreCapCylinderPhysicalSource.Incoming.capEquivalence x d n hn S hS hAb anchor B D26 dc mc
local notation "EZ" => P043CoreCapCylinderPhysicalSource.Incoming.cylinderEquivalence x d n hn S hS hAb anchor B D26 dz mz
local notation "TC" => P043CoreCapCylinderPhysicalSource.Incoming.toCap x d n hn S hS hAb anchor B D26 dc mc dz mz
local notation "TZ" => P043CoreCapCylinderPhysicalSource.Incoming.toCylinder x d n hn S hS hAb anchor B D26 dc mc dz mz
local notation "QC" => (P043IncomingPhysicalChannel.channel x d n hn S hS hAb anchor B D26 dc mc).SourceCore
local notation "QZ" => (P043IncomingCylinderChannel.channel x d n hn S hS hAb anchor B D26 dz mz).SourceCore

local notation "L" => radialDiffeomorph x d B.gamma B.gamma_pos B.gamma_lt_width.le
local notation "Dc" => P043IncomingPhysicalAtlas.cover x d n

theorem capLift_field (s : QC) (z : E4) : letI := CS;
    globalField x d S hS hAb anchor (𝓡 4) C cv (incN ((EC).symm s)) L z=s.val () z := by
  letI := CS
  exact P043RotationGlobalSignedCore.backward_field x d S hS hAb anchor D26 (𝓡 4) C cv base L Dc
    (P043CoreCapCylinderPhysicalSource.Incoming.radial_conjugacy x d n hn S anchor B) s z

#print axioms capLift_field
end Incoming
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043CoreCapCylinderRoundtrip
