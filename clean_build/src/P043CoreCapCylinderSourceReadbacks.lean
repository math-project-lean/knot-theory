import P043CoreCapCylinderPhysicalSource


/-! Literal signed/ordered and physical quotient source readings.
The original public names and proofs are retained before the f-squared roundtrip gate. -/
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

theorem signedToCylinder_ordered (s : signedC) : letI := CS;
    incZ (P043CoreCapCylinderIncoming.signedToCylinder x d n S hn hS hAb anchor B D26 s)=
      P043CoreCapCylinderIncoming.toCylinder x d n S hn hS hAb anchor B 1 (incN s) := by
  letI := CS
  exact P043RotationRankOneCore.signed_read x d S hS hAb anchor D26 SphereTimeModel Z zcv G
    (P043CoreCapCylinderIncoming.toCylinder x d n S hn hS hAb anchor B 1 (incN s))
    (P043CoreCapCylinderIncoming.toCylinder_signed x d n S hn hS hAb anchor B D26 1 (incN s)
      (signedInclusion_signed x d S hS hAb anchor D26 (𝓡 4) C cv base s))

theorem signedToCap_ordered (s : signedZ) : letI := CS;
    incN (P043CoreCapCylinderIncoming.signedToCap x d n S hn hS hAb anchor B D26 s)=
      P043CoreCapCylinderIncoming.toCap x d n S hn hS hAb anchor B 1 (incZ s) := by
  letI := CS
  exact P043RotationRankOneCore.signed_read x d S hS hAb anchor D26 (𝓡 4) C cv base
    (P043CoreCapCylinderIncoming.toCap x d n S hn hS hAb anchor B 1 (incZ s))
    (P043CoreCapCylinderIncoming.toCap_signed x d n S hn hS hAb anchor B D26 1 (incZ s)
      (signedInclusion_signed x d S hS hAb anchor D26 SphereTimeModel Z zcv G s))

variable (dc mc dz mz : ℝ)
local notation "EC" => P043CoreCapCylinderPhysicalSource.Incoming.capEquivalence x d n hn S hS hAb anchor B D26 dc mc
local notation "EZ" => P043CoreCapCylinderPhysicalSource.Incoming.cylinderEquivalence x d n hn S hS hAb anchor B D26 dz mz
local notation "TC" => P043CoreCapCylinderPhysicalSource.Incoming.toCap x d n hn S hS hAb anchor B D26 dc mc dz mz
local notation "TZ" => P043CoreCapCylinderPhysicalSource.Incoming.toCylinder x d n hn S hS hAb anchor B D26 dc mc dz mz
local notation "QC" => (P043IncomingPhysicalChannel.channel x d n hn S hS hAb anchor B D26 dc mc).SourceCore
local notation "QZ" => (P043IncomingCylinderChannel.channel x d n hn S hS hAb anchor B D26 dz mz).SourceCore

theorem capLift_toCap (s : QZ) : letI := CS;
    (EC).symm (TC s)=P043CoreCapCylinderIncoming.signedToCap x d n S hn hS hAb anchor B D26 ((EZ).symm s) := by
  letI := CS
  exact (EC).symm_apply_apply _

theorem cylinderLift_toCylinder (s : QC) : letI := CS;
    (EZ).symm (TZ s)=P043CoreCapCylinderIncoming.signedToCylinder x d n S hn hS hAb anchor B D26 ((EC).symm s) := by
  letI := CS
  exact (EZ).symm_apply_apply _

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

theorem signedToCylinder_ordered (s : signedC) : letI := CS;
    incZ (P043CoreCapCylinderOutgoing.signedToCylinder x d n S hn hS hAb anchor B D26 s)=
      P043CoreCapCylinderOutgoing.toCylinder x d n S hn hS hAb anchor B 1 (incN s) := by
  letI := CS
  exact P043RotationRankOneCore.signed_read x d S hS hAb anchor D26 OutgoingNativeProductModel Z zcv G
    (P043CoreCapCylinderOutgoing.toCylinder x d n S hn hS hAb anchor B 1 (incN s))
    (P043CoreCapCylinderOutgoing.toCylinder_signed x d n S hn hS hAb anchor B D26 1 (incN s)
      (signedInclusion_signed x d S hS hAb anchor D26 (𝓡 4) C cv base s))

theorem signedToCap_ordered (s : signedZ) : letI := CS;
    incN (P043CoreCapCylinderOutgoing.signedToCap x d n S hn hS hAb anchor B D26 s)=
      P043CoreCapCylinderOutgoing.toCap x d n S hn hS hAb anchor B 1 (incZ s) := by
  letI := CS
  exact P043RotationRankOneCore.signed_read x d S hS hAb anchor D26 (𝓡 4) C cv base
    (P043CoreCapCylinderOutgoing.toCap x d n S hn hS hAb anchor B 1 (incZ s))
    (P043CoreCapCylinderOutgoing.toCap_signed x d n S hn hS hAb anchor B D26 1 (incZ s)
      (signedInclusion_signed x d S hS hAb anchor D26 OutgoingNativeProductModel Z zcv G s))

variable (dc mc dz mz : ℝ)
local notation "EC" => P043CoreCapCylinderPhysicalSource.Outgoing.capEquivalence x d n hn S hS hAb anchor B D26 dc mc
local notation "EZ" => P043CoreCapCylinderPhysicalSource.Outgoing.cylinderEquivalence x d n hn S hS hAb anchor B D26 dz mz
local notation "TC" => P043CoreCapCylinderPhysicalSource.Outgoing.toCap x d n hn S hS hAb anchor B D26 dc mc dz mz
local notation "TZ" => P043CoreCapCylinderPhysicalSource.Outgoing.toCylinder x d n hn S hS hAb anchor B D26 dc mc dz mz
local notation "QC" => (P043OutgoingPhysical.channel x d n hn S hS hAb anchor B D26 dc mc).SourceCore
local notation "QZ" => (P043OutgoingCylinderChannel.channel x d n hn S hS hAb anchor B D26 dz mz).SourceCore

theorem capLift_toCap (s : QZ) : letI := CS;
    (EC).symm (TC s)=P043CoreCapCylinderOutgoing.signedToCap x d n S hn hS hAb anchor B D26 ((EZ).symm s) := by
  letI := CS
  exact (EC).symm_apply_apply _

theorem cylinderLift_toCylinder (s : QC) : letI := CS;
    (EZ).symm (TZ s)=P043CoreCapCylinderOutgoing.signedToCylinder x d n S hn hS hAb anchor B D26 ((EC).symm s) := by
  letI := CS
  exact (EZ).symm_apply_apply _

end Outgoing

#print axioms Incoming.signedToCylinder_ordered
#print axioms Incoming.signedToCap_ordered
#print axioms Incoming.capLift_toCap
#print axioms Incoming.cylinderLift_toCylinder
#print axioms Outgoing.signedToCylinder_ordered
#print axioms Outgoing.signedToCap_ordered
#print axioms Outgoing.capLift_toCap
#print axioms Outgoing.cylinderLift_toCylinder
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043CoreCapCylinderRoundtrip
