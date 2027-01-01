import P043CoreCapCylinderIncomingCapLiftRead
import P043CorePartialRoundtrip
import P043PhysicalRoundtripTransport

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

theorem signed_cap_roundtrip (s : signedC) (p : ActualIncomingNativeCap x d) (v : Fin 1→E4) :
    letI := CS;
    tangent x d S hS hAb anchor (𝓡 4) C cv
      (incN (P043CoreCapCylinderIncoming.signedToCap x d n S hn hS hAb anchor B D26
        (P043CoreCapCylinderIncoming.signedToCylinder x d n S hn hS hAb anchor B D26 s))) p v=
      fN p^2 • tangent x d S hS hAb anchor (𝓡 4) C cv (incN s) p v := by
  letI := CS
  have h1 := signedToCap_ordered x d n hn S hS hAb anchor B D26
    (P043CoreCapCylinderIncoming.signedToCylinder x d n S hn hS hAb anchor B D26 s)
  have h2 := congrArg (P043CoreCapCylinderIncoming.toCap x d n S hn hS hAb anchor B 1)
    (signedToCylinder_ordered x d n hn S hS hAb anchor B D26 s)
  have he := h1.trans h2
  have ht := congrArg (fun t : P043CoreCapCylinderIncoming.CapCore x d n S hn hS hAb anchor B 1 =>
    tangent x d S hS hAb anchor (𝓡 4) C cv t p v) he
  have hround := pairedCore_roundtrip_target x d S hS hAb anchor (𝓡 4) SphereTimeModel C cv Z zcv F
    fZ fN (incoming_f_smooth x d n S hn anchor B)
    (P043RotationIncomingCapCutoff.f_smooth x d n S hn anchor B)
    (P043CoreCapCylinderSupport.Incoming.cylinder_f_support x d n S hn anchor B)
    (P043CoreCapCylinderSupport.Incoming.cap_f_support x d n S hn anchor B)
    (P043CoreCapCylinderIncoming.match_source x d n S hn anchor B)
    (P043CoreCapCylinderIncoming.match_target x d n S hn anchor B) (incN s) p v
  exact ht.trans hround

theorem signed_cylinder_roundtrip (s : signedZ) (p : IncomingCylinder) (v : Fin 1→Model 3×ℝ) :
    letI := CS;
    tangent x d S hS hAb anchor SphereTimeModel Z zcv
      (incZ (P043CoreCapCylinderIncoming.signedToCylinder x d n S hn hS hAb anchor B D26
        (P043CoreCapCylinderIncoming.signedToCap x d n S hn hS hAb anchor B D26 s))) p v=
      fZ p^2 • tangent x d S hS hAb anchor SphereTimeModel Z zcv (incZ s) p v := by
  letI := CS
  have h1 := signedToCylinder_ordered x d n hn S hS hAb anchor B D26
    (P043CoreCapCylinderIncoming.signedToCap x d n S hn hS hAb anchor B D26 s)
  have h2 := congrArg (P043CoreCapCylinderIncoming.toCylinder x d n S hn hS hAb anchor B 1)
    (signedToCap_ordered x d n hn S hS hAb anchor B D26 s)
  have he := h1.trans h2
  have ht := congrArg (fun t : P043CoreCapCylinderIncoming.CylinderCore x d n S hS hAb anchor 1 =>
    tangent x d S hS hAb anchor SphereTimeModel Z zcv t p v) he
  have hround := pairedCore_roundtrip_source x d S hS hAb anchor (𝓡 4) SphereTimeModel C cv Z zcv F
    fZ fN (incoming_f_smooth x d n S hn anchor B)
    (P043RotationIncomingCapCutoff.f_smooth x d n S hn anchor B)
    (P043CoreCapCylinderSupport.Incoming.cylinder_f_support x d n S hn anchor B)
    (P043CoreCapCylinderSupport.Incoming.cap_f_support x d n S hn anchor B)
    (P043CoreCapCylinderIncoming.match_source x d n S hn anchor B)
    (P043CoreCapCylinderIncoming.match_target x d n S hn anchor B) (incZ s) p v
  exact ht.trans hround

variable (dc mc dz mz : ℝ)
local notation "EC" => P043CoreCapCylinderPhysicalSource.Incoming.capEquivalence x d n hn S hS hAb anchor B D26 dc mc
local notation "EZ" => P043CoreCapCylinderPhysicalSource.Incoming.cylinderEquivalence x d n hn S hS hAb anchor B D26 dz mz
local notation "TC" => P043CoreCapCylinderPhysicalSource.Incoming.toCap x d n hn S hS hAb anchor B D26 dc mc dz mz
local notation "TZ" => P043CoreCapCylinderPhysicalSource.Incoming.toCylinder x d n hn S hS hAb anchor B D26 dc mc dz mz
local notation "QC" => (P043IncomingPhysicalChannel.channel x d n hn S hS hAb anchor B D26 dc mc).SourceCore
local notation "QZ" => (P043IncomingCylinderChannel.channel x d n hn S hS hAb anchor B D26 dz mz).SourceCore

abbrev cap_roundtrip_tangent (s : QC) (p : ActualIncomingNativeCap x d) (v : Fin 1→E4) :=
  letI := CS
  P043PhysicalRoundtripTransport.transport_roundtrip
    (fun t : QC => TZ t) (fun t : QZ => TC t)
    (fun t : QC => (EC).symm t) (fun t : QZ => (EZ).symm t)
    (fun t : signedC => P043CoreCapCylinderIncoming.signedToCylinder x d n S hn hS hAb anchor B D26 t)
    (fun t : signedZ => P043CoreCapCylinderIncoming.signedToCap x d n S hn hS hAb anchor B D26 t)
    (fun t : signedC => tangent x d S hS hAb anchor (𝓡 4) C cv (incN t) p v)
    (fun a : InitialFibre x d S hS hAb anchor => fN p^2 • a)
    s
    (capLift_toCap x d n hn S hS hAb anchor B D26 dc mc dz mz (TZ s))
    (cylinderLift_toCylinder x d n hn S hS hAb anchor B D26 dc mc dz mz s)
    (signed_cap_roundtrip x d n hn S hS hAb anchor B D26 ((EC).symm s) p v)

abbrev cylinder_roundtrip_tangent (s : QZ) (p : IncomingCylinder) (v : Fin 1→Model 3×ℝ) :=
  letI := CS
  P043PhysicalRoundtripTransport.transport_roundtrip
    (fun t : QZ => TC t) (fun t : QC => TZ t)
    (fun t : QZ => (EZ).symm t) (fun t : QC => (EC).symm t)
    (fun t : signedZ => P043CoreCapCylinderIncoming.signedToCap x d n S hn hS hAb anchor B D26 t)
    (fun t : signedC => P043CoreCapCylinderIncoming.signedToCylinder x d n S hn hS hAb anchor B D26 t)
    (fun t : signedZ => tangent x d S hS hAb anchor SphereTimeModel Z zcv (incZ t) p v)
    (fun a : InitialFibre x d S hS hAb anchor => fZ p^2 • a)
    s
    (cylinderLift_toCylinder x d n hn S hS hAb anchor B D26 dc mc dz mz (TC s))
    (capLift_toCap x d n hn S hS hAb anchor B D26 dc mc dz mz s)
    (signed_cylinder_roundtrip x d n hn S hS hAb anchor B D26 ((EZ).symm s) p v)

local notation "L" => radialDiffeomorph x d B.gamma B.gamma_pos B.gamma_lt_width.le
local notation "Dc" => P043IncomingPhysicalAtlas.cover x d n

theorem cap_roundtrip_field (s : QC) (z : E4) (v : Fin 1→E4) : letI := CS;
    (TC (TZ s)).val () z v=fN ((L).symm z)^2 • s.val () z v := by
  letI := CS
  have h := cap_roundtrip_tangent x d n hn S hS hAb anchor B D26 dc mc dz mz s
    ((L).symm z) (fun k=>mfderiv (𝓡 4) (𝓡 4) (L).symm z (v k))
  have hl := DFunLike.congr_fun
    (capLift_field x d n hn S hS hAb anchor B D26 dc mc (TC (TZ s)) z) v
  have hr := DFunLike.congr_fun
    (capLift_field x d n hn S hS hAb anchor B D26 dc mc s z) v
  have hwr := congrArg (fun a : InitialFibre x d S hS hAb anchor => fN ((L).symm z)^2 • a) hr
  exact hl.symm.trans (h.trans hwr)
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

theorem signed_cap_roundtrip (s : signedC) (p : N) (v : Fin 1→E4) : letI := CS;
    tangent x d S hS hAb anchor (𝓡 4) C cv
      (incN (P043CoreCapCylinderOutgoing.signedToCap x d n S hn hS hAb anchor B D26
        (P043CoreCapCylinderOutgoing.signedToCylinder x d n S hn hS hAb anchor B D26 s))) p v=
      fN p^2 • tangent x d S hS hAb anchor (𝓡 4) C cv (incN s) p v := by
  letI := CS
  have h1 := signedToCap_ordered x d n hn S hS hAb anchor B D26
    (P043CoreCapCylinderOutgoing.signedToCylinder x d n S hn hS hAb anchor B D26 s)
  have h2 := congrArg (P043CoreCapCylinderOutgoing.toCap x d n S hn hS hAb anchor B 1)
    (signedToCylinder_ordered x d n hn S hS hAb anchor B D26 s)
  have he := h1.trans h2
  have ht := congrArg (fun t : P043CoreCapCylinderOutgoing.CapCore x d n S hn hS hAb anchor B 1 =>
    tangent x d S hS hAb anchor (𝓡 4) C cv t p v) he
  have hround := pairedCore_roundtrip_target x d S hS hAb anchor (𝓡 4) OutgoingNativeProductModel C cv Z zcv F
    fZ fN (outgoing_f_smooth x d n S hn anchor B hS)
    (P043RotationOutgoingCapCutoff.f_smooth x d n S hn anchor B hS)
    (P043CoreCapCylinderSupport.Outgoing.cylinder_f_support x d n S hn anchor B hS)
    (P043CoreCapCylinderSupport.Outgoing.cap_f_support x d n S hn anchor B hS)
    (P043CoreCapCylinderOutgoing.match_source x d n S hn hS anchor B)
    (P043CoreCapCylinderOutgoing.match_target x d n S hn hS anchor B) (incN s) p v
  exact ht.trans hround

theorem signed_cylinder_roundtrip (s : signedZ) (p : OutgoingCylinder x d n) (v : Fin 1→BoundaryCoord×ℝ) :
    letI := CS;
    tangent x d S hS hAb anchor OutgoingNativeProductModel Z zcv
      (incZ (P043CoreCapCylinderOutgoing.signedToCylinder x d n S hn hS hAb anchor B D26
        (P043CoreCapCylinderOutgoing.signedToCap x d n S hn hS hAb anchor B D26 s))) p v=
      fZ p^2 • tangent x d S hS hAb anchor OutgoingNativeProductModel Z zcv (incZ s) p v := by
  letI := CS
  have h1 := signedToCylinder_ordered x d n hn S hS hAb anchor B D26
    (P043CoreCapCylinderOutgoing.signedToCap x d n S hn hS hAb anchor B D26 s)
  have h2 := congrArg (P043CoreCapCylinderOutgoing.toCylinder x d n S hn hS hAb anchor B 1)
    (signedToCap_ordered x d n hn S hS hAb anchor B D26 s)
  have he := h1.trans h2
  have ht := congrArg (fun t : P043CoreCapCylinderOutgoing.CylinderCore x d n S hn hS hAb anchor 1 =>
    tangent x d S hS hAb anchor OutgoingNativeProductModel Z zcv t p v) he
  have hround := pairedCore_roundtrip_source x d S hS hAb anchor (𝓡 4) OutgoingNativeProductModel C cv Z zcv F
    fZ fN (outgoing_f_smooth x d n S hn anchor B hS)
    (P043RotationOutgoingCapCutoff.f_smooth x d n S hn anchor B hS)
    (P043CoreCapCylinderSupport.Outgoing.cylinder_f_support x d n S hn anchor B hS)
    (P043CoreCapCylinderSupport.Outgoing.cap_f_support x d n S hn anchor B hS)
    (P043CoreCapCylinderOutgoing.match_source x d n S hn hS anchor B)
    (P043CoreCapCylinderOutgoing.match_target x d n S hn hS anchor B) (incZ s) p v
  exact ht.trans hround

variable (dc mc dz mz : ℝ)
local notation "EC" => P043CoreCapCylinderPhysicalSource.Outgoing.capEquivalence x d n hn S hS hAb anchor B D26 dc mc
local notation "EZ" => P043CoreCapCylinderPhysicalSource.Outgoing.cylinderEquivalence x d n hn S hS hAb anchor B D26 dz mz
local notation "TC" => P043CoreCapCylinderPhysicalSource.Outgoing.toCap x d n hn S hS hAb anchor B D26 dc mc dz mz
local notation "TZ" => P043CoreCapCylinderPhysicalSource.Outgoing.toCylinder x d n hn S hS hAb anchor B D26 dc mc dz mz
local notation "QC" => (P043OutgoingPhysical.channel x d n hn S hS hAb anchor B D26 dc mc).SourceCore
local notation "QZ" => (P043OutgoingCylinderChannel.channel x d n hn S hS hAb anchor B D26 dz mz).SourceCore

abbrev cap_roundtrip_tangent (s : QC) (p : N) (v : Fin 1→E4) :=
  letI := CS
  P043PhysicalRoundtripTransport.transport_roundtrip
    (fun t : QC => TZ t) (fun t : QZ => TC t)
    (fun t : QC => (EC).symm t) (fun t : QZ => (EZ).symm t)
    (fun t : signedC => P043CoreCapCylinderOutgoing.signedToCylinder x d n S hn hS hAb anchor B D26 t)
    (fun t : signedZ => P043CoreCapCylinderOutgoing.signedToCap x d n S hn hS hAb anchor B D26 t)
    (fun t : signedC => tangent x d S hS hAb anchor (𝓡 4) C cv (incN t) p v)
    (fun a : InitialFibre x d S hS hAb anchor => fN p^2 • a)
    s
    (capLift_toCap x d n hn S hS hAb anchor B D26 dc mc dz mz (TZ s))
    (cylinderLift_toCylinder x d n hn S hS hAb anchor B D26 dc mc dz mz s)
    (signed_cap_roundtrip x d n hn S hS hAb anchor B D26 ((EC).symm s) p v)

abbrev cylinder_roundtrip_tangent (s : QZ) (p : OutgoingCylinder x d n) (v : Fin 1→BoundaryCoord×ℝ) :=
  letI := CS
  P043PhysicalRoundtripTransport.transport_roundtrip
    (fun t : QZ => TC t) (fun t : QC => TZ t)
    (fun t : QZ => (EZ).symm t) (fun t : QC => (EC).symm t)
    (fun t : signedZ => P043CoreCapCylinderOutgoing.signedToCap x d n S hn hS hAb anchor B D26 t)
    (fun t : signedC => P043CoreCapCylinderOutgoing.signedToCylinder x d n S hn hS hAb anchor B D26 t)
    (fun t : signedZ => tangent x d S hS hAb anchor OutgoingNativeProductModel Z zcv (incZ t) p v)
    (fun a : InitialFibre x d S hS hAb anchor => fZ p^2 • a)
    s
    (cylinderLift_toCylinder x d n hn S hS hAb anchor B D26 dc mc dz mz (TC s))
    (capLift_toCap x d n hn S hS hAb anchor B D26 dc mc dz mz s)
    (signed_cylinder_roundtrip x d n hn S hS hAb anchor B D26 ((EZ).symm s) p v)
end Outgoing

#print axioms Incoming.cap_roundtrip_field
#print axioms Incoming.cylinder_roundtrip_tangent
#print axioms Outgoing.cap_roundtrip_tangent
#print axioms Outgoing.cylinder_roundtrip_tangent
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043CoreCapCylinderRoundtrip
