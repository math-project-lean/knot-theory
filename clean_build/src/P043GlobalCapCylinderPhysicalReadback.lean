import P043CoreCapCylinderIncomingCapLiftRead
import P043RotationIncomingEnergyCores
import P043RotationOutgoingRefinementEnergy
import P043RotationCylinderRefinementEnergy
/-! The literal physical cap/cylinder source columns compose to f squared.
The signed quotient equivalences cancel before the actual derivative inverse. -/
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
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043GlobalCapCylinderPhysicalReadback
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDSectors ASDAdjoint
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapFilledHausdorff
open KnotHolonomy.ContractRevision20261109.SourceActualCapSphereRegularity (SphereTimeModel)
open Geometry.GG41Original Geometry.GG41Product Geometry.GG26CanonicalFibre
open P037OriginalFlat P037NativeAtlas P037ActualNative P037IncomingAuxiliary P037IncomingGeometry
open P039FlatSignedSource P043RotationNativeCoordinates P043RotationPartialCopy
open P043RotationPhysicalCutoff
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
local notation "Zs" => P043IncomingCylinderAtlas.charts n
local notation "Dz" => P043IncomingCylinderAtlas.coverData n x d B.gamma B.gamma_pos B.gamma_lt_width.le
local notation "h0" => P043PhysicalCylinderProjection.Incoming.action_zero n
local notation "ha" => P043PhysicalCylinderProjection.Incoming.action_add n
local notation "ht" => P043PhysicalCylinderProjection.Incoming.orbit_type n

local notation "capOld" => P043RotationIncomingEnergy.oldCore x d n hn S hS hAb anchor B D26
local notation "cylinderOld" => P043RotationCylinderRefinementEnergy.Incoming.oldCore x d n hn S hS hAb anchor B D26

theorem cap_lift (s : QC) : letI := CS; incN ((EC).symm s)=capOld s := by
  letI := CS
  apply P043RotationNativeCoordinates.globalField_injective x d S hS hAb anchor (𝓡 4) C cv L
  funext z
  have hleft := P043CoreCapCylinderRoundtrip.Incoming.capLift_field
    x d n hn S hS hAb anchor B D26 dc mc s z
  have hright := P043RotationIncomingEnergy.oldCore_global
    x d n hn S hS hAb anchor B D26 s z
  exact hleft.trans hright.symm

theorem cylinder_lift (s : QZ) : incZ ((EZ).symm s)=cylinderOld s := by
  apply NativeCompactCore.ext_on
  intro i z hz
  let p := P043RotationRestrictedCore.pointIndex SphereTimeModel Z i z hz
  have hp : z∈(Zs p).target :=
    P043RotationRestrictedCore.pointIndex_target SphereTimeModel Z G h0 ha ht i z hz
  apply ContinuousMultilinearMap.ext
  intro v
  have hleft := P043RotationRestrictedCore.liftSigned_read
    x d S hS hAb anchor D26 SphereTimeModel Z zcv G h0 ha ht
    (P043RotationLocalSignedCore.backward x d S hS hAb anchor D26 SphereTimeModel Zs G Dz s)
    p z hp v
  have hmiddle := P043RotationLocalSignedCore.backward_slots
    x d S hS hAb anchor D26 SphereTimeModel Zs G Dz s p z v
  have hright := P043RotationRefinementEnergy.oldCore_read
    x d S hS hAb anchor D26 SphereTimeModel Z zcv G h0 ha ht Dz s p z hp
  exact (hleft.trans hmiddle).trans ((congrArg (fun T=>T v) hright).symm)

theorem forward_old (s : QC) : letI := CS;
    cylinderOld (TZ s)=P043CoreCapCylinderIncoming.toCylinder x d n S hn hS hAb anchor B 1 (capOld s) := by
  letI := CS
  rw [←cylinder_lift x d n hn S hS hAb anchor B D26 dz mz,
    P043CoreCapCylinderRoundtrip.Incoming.cylinderLift_toCylinder,
    P043CoreCapCylinderRoundtrip.Incoming.signedToCylinder_ordered,
    cap_lift x d n hn S hS hAb anchor B D26 dc mc]

theorem inverse_old (s : QZ) : letI := CS;
    capOld (TC s)=P043CoreCapCylinderIncoming.toCap x d n S hn hS hAb anchor B 1 (cylinderOld s) := by
  letI := CS
  have hcap := cap_lift x d n hn S hS hAb anchor B D26 dc mc (TC s)
  have hcancel := congrArg (fun t : signedC=>incN t)
    (P043CoreCapCylinderRoundtrip.Incoming.capLift_toCap
      x d n hn S hS hAb anchor B D26 dc mc dz mz s)
  have hsigned := P043CoreCapCylinderRoundtrip.Incoming.signedToCap_ordered
    x d n hn S hS hAb anchor B D26 ((EZ).symm s)
  have hcylinder := congrArg (P043CoreCapCylinderIncoming.toCap x d n S hn hS hAb anchor B 1)
    (cylinder_lift x d n hn S hS hAb anchor B D26 dz mz s)
  exact hcap.symm.trans (hcancel.trans (hsigned.trans hcylinder))

end Incoming

namespace Outgoing
local instance : T2Space (OutgoingBoundary x d n) := by
  letI := capFilled_t2Space x d n
  exact (outgoingBoundaryHomeomorph x d n (NeZero.pos n)).t2Space
local instance : ChartedSpace BoundaryCoord (OutgoingBoundary x d n) :=
  outgoingBoundaryChartedSpace x d n (NeZero.pos n)
local notation "CS" => P037OutgoingAtlas.chartedSpace x d n hn S anchor B
local notation "N" => GG40OutgoingAuxiliary.ActualOutgoingAuxiliaryNativeCap x d n hn
local instance : T2Space N := GG40OutgoingAuxiliary.outgoingNativeAuxiliary_hausdorff x d n hn
local notation "C" => P043OutgoingPhysical.oldCharts x d n hn S anchor B hS
local notation "cv" => P043OutgoingPhysical.oldCharts_cover x d n hn S anchor B hS
local notation "base" => outgoingCapFiniteDiffeomorph x d S hS anchor hn B
local notation "Z" => P043OutgoingCylinderAtlas.oldCharts x d n hn
local notation "zcv" => P043OutgoingCylinderAtlas.oldCharts_cover x d n hn
local notation "G" => outgoingCylinderFiniteDiffeomorph x d n hn
local notation "F" => P043RotationOutgoingCylinderPosting.toCap x d n hn S anchor B hS
local notation "fN" => P043RotationOutgoingCapCutoff.f x d n S hn anchor B hS
local notation "fZ" => fOutgoing x d n S hn anchor B
local notation "incN" => signedInclusion x d S hS hAb anchor D26 (𝓡 4) C cv base
local notation "incZ" => signedInclusion x d S hS hAb anchor D26 OutgoingNativeProductModel Z zcv G
local notation "signedC" => P039ActualSignedCapSource.Outgoing.Core x d n hn S hS hAb anchor B D26
local notation "signedZ" => P043CoreCapCylinderOutgoing.SignedCylinderCore x d n S hn hS hAb anchor D26
variable (dc mc dz mz : ℝ)
local notation "EC" => P043CoreCapCylinderPhysicalSource.Outgoing.capEquivalence x d n hn S hS hAb anchor B D26 dc mc
local notation "EZ" => P043CoreCapCylinderPhysicalSource.Outgoing.cylinderEquivalence x d n hn S hS hAb anchor B D26 dz mz
local notation "TC" => P043CoreCapCylinderPhysicalSource.Outgoing.toCap x d n hn S hS hAb anchor B D26 dc mc dz mz
local notation "TZ" => P043CoreCapCylinderPhysicalSource.Outgoing.toCylinder x d n hn S hS hAb anchor B D26 dc mc dz mz
local notation "QC" => (P043OutgoingPhysical.channel x d n hn S hS hAb anchor B D26 dc mc).SourceCore
local notation "QZ" => (P043OutgoingCylinderChannel.channel x d n hn S hS hAb anchor B D26 dz mz).SourceCore

local notation "Cs" => P043OutgoingPhysical.charts x d n hn S anchor B hS
local notation "Dc" => P043OutgoingPhysical.coverData x d n hn S anchor B hS
local notation "h0c" => P043OutgoingPhysical.base_zero x d n hn S anchor B hS
local notation "hac" => P043OutgoingPhysical.base_add x d n hn S anchor B hS
local notation "htc" => P043OutgoingPhysical.base_orbit_type x d n hn S anchor B hS
local notation "Zs" => P043OutgoingCylinderAtlas.charts x d n hn
local notation "Dz" => P043OutgoingCylinderAtlas.coverData x d n hn S hS anchor B
local notation "h0" => P043PhysicalCylinderProjection.Outgoing.action_zero x d n hn
local notation "ha" => P043PhysicalCylinderProjection.Outgoing.action_add x d n hn
local notation "ht" => P043PhysicalCylinderProjection.Outgoing.orbit_type x d n hn

local notation "capOld" => P043RotationOutgoingRefinementEnergy.oldCore x d n hn S hS hAb anchor B D26
local notation "cylinderOld" => P043RotationCylinderRefinementEnergy.Outgoing.oldCore x d n hn S hS hAb anchor B D26

theorem cap_lift (s : QC) : letI := CS; incN ((EC).symm s)=capOld s := by
  letI := CS
  letI : T2Space (GG40OutgoingAuxiliary.ActualOutgoingAuxiliaryPhysicalCap x d) :=
    GG40OutgoingAuxiliary.outgoingAuxiliary_hausdorff x d
  apply NativeCompactCore.ext_on
  intro i z hz
  let p := P043RotationRestrictedCore.pointIndex (𝓡 4) C i z hz
  have hp : z∈(Cs p).target :=
    P043RotationRestrictedCore.pointIndex_target (𝓡 4) C base h0c hac htc i z hz
  apply ContinuousMultilinearMap.ext
  intro v
  have hleft := P043RotationRestrictedCore.liftSigned_read
    x d S hS hAb anchor D26 (𝓡 4) C cv base h0c hac htc
    (P043RotationLocalSignedCore.backward x d S hS hAb anchor D26 (𝓡 4) Cs base Dc s)
    p z hp v
  have hmiddle := P043RotationLocalSignedCore.backward_slots
    x d S hS hAb anchor D26 (𝓡 4) Cs base Dc s p z v
  have hright := P043RotationRefinementEnergy.oldCore_read
    x d S hS hAb anchor D26 (𝓡 4) C cv base h0c hac htc Dc s p z hp
  exact (hleft.trans hmiddle).trans ((congrArg (fun T=>T v) hright).symm)

theorem cylinder_lift (s : QZ) : incZ ((EZ).symm s)=cylinderOld s := by
  apply NativeCompactCore.ext_on
  intro i z hz
  let p := P043RotationRestrictedCore.pointIndex OutgoingNativeProductModel Z i z hz
  have hp : z∈(Zs p).target :=
    P043RotationRestrictedCore.pointIndex_target OutgoingNativeProductModel Z G h0 ha ht i z hz
  apply ContinuousMultilinearMap.ext
  intro v
  have hleft := P043RotationRestrictedCore.liftSigned_read
    x d S hS hAb anchor D26 OutgoingNativeProductModel Z zcv G h0 ha ht
    (P043RotationLocalSignedCore.backward x d S hS hAb anchor D26 OutgoingNativeProductModel Zs G Dz s)
    p z hp v
  have hmiddle := P043RotationLocalSignedCore.backward_slots
    x d S hS hAb anchor D26 OutgoingNativeProductModel Zs G Dz s p z v
  have hright := P043RotationRefinementEnergy.oldCore_read
    x d S hS hAb anchor D26 OutgoingNativeProductModel Z zcv G h0 ha ht Dz s p z hp
  exact (hleft.trans hmiddle).trans ((congrArg (fun T=>T v) hright).symm)

theorem forward_old (s : QC) : letI := CS;
    cylinderOld (TZ s)=P043CoreCapCylinderOutgoing.toCylinder x d n S hn hS hAb anchor B 1 (capOld s) := by
  letI := CS
  have hcylinder := cylinder_lift x d n hn S hS hAb anchor B D26 dz mz (TZ s)
  have hcancel := congrArg (fun t : signedZ=>incZ t)
    (P043CoreCapCylinderRoundtrip.Outgoing.cylinderLift_toCylinder
      x d n hn S hS hAb anchor B D26 dc mc dz mz s)
  have hsigned := P043CoreCapCylinderRoundtrip.Outgoing.signedToCylinder_ordered
    x d n hn S hS hAb anchor B D26 ((EC).symm s)
  have hcap := congrArg (P043CoreCapCylinderOutgoing.toCylinder x d n S hn hS hAb anchor B 1)
    (cap_lift x d n hn S hS hAb anchor B D26 dc mc s)
  exact hcylinder.symm.trans (hcancel.trans (hsigned.trans hcap))

theorem inverse_old (s : QZ) : letI := CS;
    capOld (TC s)=P043CoreCapCylinderOutgoing.toCap x d n S hn hS hAb anchor B 1 (cylinderOld s) := by
  letI := CS
  have hcap := cap_lift x d n hn S hS hAb anchor B D26 dc mc (TC s)
  have hcancel := congrArg (fun t : signedC=>incN t)
    (P043CoreCapCylinderRoundtrip.Outgoing.capLift_toCap
      x d n hn S hS hAb anchor B D26 dc mc dz mz s)
  have hsigned := P043CoreCapCylinderRoundtrip.Outgoing.signedToCap_ordered
    x d n hn S hS hAb anchor B D26 ((EZ).symm s)
  have hcylinder := congrArg (P043CoreCapCylinderOutgoing.toCap x d n S hn hS hAb anchor B 1)
    (cylinder_lift x d n hn S hS hAb anchor B D26 dz mz s)
  exact hcap.symm.trans (hcancel.trans (hsigned.trans hcylinder))

end Outgoing

#print axioms Incoming.forward_old
#print axioms Incoming.inverse_old
#print axioms Outgoing.forward_old
#print axioms Outgoing.inverse_old
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043GlobalCapCylinderPhysicalReadback
