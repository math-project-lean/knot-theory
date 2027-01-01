import P053KernelApplication
import P043SourceLocalInversePhysical028
set_option linter.unusedSectionVars false

/-! Exact preserved original physical-end section; every remaining section is mandatory in the final aggregator. -/

section P043SourceLocalInverseAssemblyPart2
set_option maxErrors 1 -- P043_MINIMAL_INVERSE_INSTRUMENTATION

section SourceAssemblyPart6

/-! Literal physical outgoing cap/cylinder source readings. The actual
finite quotient equivalences are cancelled before reading the genuine
native partial map, so every tangent and every zero branch is retained. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 300000
set_option maxRecDepth 8192
open Set Function Filter Topology Manifold
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043CoreCapCylinderOutgoingFieldRead
open Geometry.GG02.OriginalWeight809 Geometry.GG02.Reentry983 Geometry.GG02.Reentry1002
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDSectors ASDAdjoint
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapFilledHausdorff
open Geometry.GG41Original Geometry.GG41Product Geometry.GG26CanonicalFibre
open GG40OutgoingAuxiliary Geometry.GG40OutgoingAuxiliary
open P037OriginalFlat P037NativeAtlas P037ActualNative
open P039FlatSignedSource P043RotationNativeCoordinates P043RotationNativeLocalField
open P043RotationPhysicalCutoff
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) [NeZero n]
  (hS : S.GeometryConditions) (hAb : AbelianBoundary S) (anchor : Circle)
  (w : P037SameWitness.Paired x d n S hn anchor) (D26 : GG26Data x d S hS hAb anchor)
local instance : ChartedSpace BoundaryCoord (OutgoingBoundary x d n) :=
  outgoingBoundaryChartedSpace x d n (NeZero.pos n)
local instance : T2Space (OutgoingBoundary x d n) := by
  letI := capFilled_t2Space x d n
  exact (outgoingBoundaryHomeomorph x d n (NeZero.pos n)).t2Space
local notation "N" => ActualOutgoingAuxiliaryNativeCap x d n hn
local instance : T2Space N := outgoingNativeAuxiliary_hausdorff x d n hn
local notation "CS" => P037OutgoingAtlas.chartedSpace x d n hn S anchor w.B
local notation "C" => P043OutgoingPhysical.oldCharts x d n hn S anchor w.B hS
local notation "cv" => P043OutgoingPhysical.oldCharts_cover x d n hn S anchor w.B hS
local notation "base" => outgoingCapFiniteDiffeomorph x d S hS anchor hn w.B
local notation "Z" => P043OutgoingCylinderAtlas.oldCharts x d n hn
local notation "zcv" => P043OutgoingCylinderAtlas.oldCharts_cover x d n hn
local notation "G" => outgoingCylinderFiniteDiffeomorph x d n hn
local notation "J" => OutgoingNativeProductModel
local notation "F" => P043RotationOutgoingCylinderPosting.toCap x d n hn S anchor w.B hS
local notation "fN" => P043RotationOutgoingCapCutoff.f x d n S hn anchor w.B hS
local notation "fZ" => fOutgoing x d n S hn anchor w.B
local notation "incN" => signedInclusion x d S hS hAb anchor D26 (𝓡 4) C cv base
local notation "incZ" => signedInclusion x d S hS hAb anchor D26 J Z zcv G
variable (dc mc dz mz : ℝ)
local notation "EC" => P043CoreCapCylinderPhysicalSource.Outgoing.capEquivalence x d n hn S hS hAb anchor w.B D26 dc mc
local notation "EZ" => P043CoreCapCylinderPhysicalSource.Outgoing.cylinderEquivalence x d n hn S hS hAb anchor w.B D26 dz mz
local notation "TC" => P043CoreCapCylinderPhysicalSource.Outgoing.toCap x d n hn S hS hAb anchor w.B D26 dc mc dz mz
local notation "TZ" => P043CoreCapCylinderPhysicalSource.Outgoing.toCylinder x d n hn S hS hAb anchor w.B D26 dc mc dz mz
local notation "QC" => (P043OutgoingPhysical.channel x d n hn S hS hAb anchor w.B D26 dc mc).SourceCore
local notation "QZ" => (P043OutgoingCylinderChannel.channel x d n hn S hS hAb anchor w.B D26 dz mz).SourceCore
local notation "old" => P043RotationOutgoingPhysicalSource.oldCore x d n S hS hAb anchor hn w D26

p043_incoming_canonical_observe "physical_ends_029"
def toCap_tangent (s : QZ) (p : N) (v : Fin 1→E4) :=
  letI := CS
  let hCapLift := P043RotationCapPhysicalReadbacks.outgoing_capLift
    x d n S hS hAb anchor hn w D26 dc mc (TC s)
  let hQuotient := P043CoreCapCylinderRoundtrip.Outgoing.capLift_toCap
    x d n hn S hS hAb anchor w.B D26 dc mc dz mz s
  let hSigned := P043CoreCapCylinderRoundtrip.Outgoing.signedToCap_ordered
    x d n hn S hS hAb anchor w.B D26 ((EZ).symm s)
  let hOrdered := hCapLift.symm.trans ((congrArg incN hQuotient).trans hSigned)
  let hTangent := congrArg
    (fun t => tangent x d S hS hAb anchor (𝓡 4) C cv t p v) hOrdered
  hTangent.trans (P043PartialCopyReadbacks.pairedCore_tangent x d S hS hAb anchor
    J (𝓡 4) Z zcv C cv (F).symm (incZ ((EZ).symm s)) fN fZ
    (P043RotationOutgoingCapCutoff.f_smooth x d n S hn anchor w.B hS)
    (P043CoreCapCylinderSupport.Outgoing.cap_f_support x d n S hn anchor w.B hS)
    (P043CoreCapCylinderSupport.Outgoing.cylinder_f_support x d n S hn anchor w.B hS)
    (P043CoreCapCylinderOutgoing.match_target x d n S hn hS anchor w.B) p v)

p043_incoming_canonical_observe "physical_ends_030"
def toCylinder_tangent (s : QC) (p : OutgoingCylinder x d n) (v : Fin 1→BoundaryCoord×ℝ) :=
  letI := CS
  let hCapLift := P043RotationCapPhysicalReadbacks.outgoing_capLift
    x d n S hS hAb anchor hn w D26 dc mc s
  let hQuotient := P043CoreCapCylinderRoundtrip.Outgoing.cylinderLift_toCylinder
    x d n hn S hS hAb anchor w.B D26 dc mc dz mz s
  let hSigned := P043CoreCapCylinderRoundtrip.Outgoing.signedToCylinder_ordered
    x d n hn S hS hAb anchor w.B D26 ((EC).symm s)
  let hOrdered := (congrArg incZ hQuotient).trans hSigned
  let hTangent := congrArg
    (fun t => tangent x d S hS hAb anchor J Z zcv t p v) hOrdered
  let hRead := P043PartialCopyReadbacks.pairedCore_tangent x d S hS hAb anchor
    (𝓡 4) J C cv Z zcv F (incN ((EC).symm s)) fZ fN
    (outgoing_f_smooth x d n S hn anchor w.B hS)
    (P043CoreCapCylinderSupport.Outgoing.cylinder_f_support x d n S hn anchor w.B hS)
    (P043CoreCapCylinderSupport.Outgoing.cap_f_support x d n S hn anchor w.B hS)
    (P043CoreCapCylinderOutgoing.match_source x d n S hn hS anchor w.B) p v
  let hInput := congrArg
    (fun t => fZ p • tangent x d S hS hAb anchor (𝓡 4) C cv t (F p)
      (fun a=>mfderiv J (𝓡 4) F p (v a))) hCapLift
  hTangent.trans (hRead.trans hInput)

p043_incoming_canonical_observe "physical_ends_031"
theorem toCap_localField (s : QZ) (q : KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.Outgoing809.actual962FullPiece x d n)
    (z : E4) (v : Fin 1→E4) : letI := CS;
    let P := P043RotationOutgoingCapParameter.parameter x d n hn S anchor w.B hS q
    localField x d S hS hAb anchor (𝓡 4) C cv (old (TC s)) P z v=
      fN (P z) • tangent x d S hS hAb anchor J Z zcv (incZ ((EZ).symm s))
        ((F).symm (P z))
        (fun a=>mfderiv (𝓡 4) J (F).symm (P z) (mfderiv (𝓡 4) (𝓡 4) P z (v a))) := by
  letI := CS
  let P := P043RotationOutgoingCapParameter.parameter x d n hn S anchor w.B hS q
  have hCap := toCap_tangent x d n hn S hS hAb anchor w D26 dc mc dz mz s (P z)
    (fun a : Fin 1 => mfderiv (𝓡 4) (𝓡 4) P z (v a))
  p053_kernel_application (hCap) []

p043_incoming_canonical_observe "physical_ends_032"
theorem toCap_zero (s : QZ) (p : N) (hf : letI := CS;fN p=0) (v : Fin 1→E4) :
    letI := CS;tangent x d S hS hAb anchor (𝓡 4) C cv (old (TC s)) p v=0 := by
  letI := CS
  have hCap := toCap_tangent x d n hn S hS hAb anchor w D26 dc mc dz mz s p v
  let T := tangent x d S hS hAb anchor J Z zcv (incZ ((EZ).symm s))
    ((F).symm p) (fun a : Fin 1 => mfderiv (𝓡 4) J (F).symm p (v a))
  have hScalar := congrArg (fun c : ℝ => c • T) hf
  p053_kernel_application (hCap.trans (hScalar.trans (zero_smul ℝ T))) []

#print axioms toCap_tangent
#print axioms toCylinder_tangent
#print axioms toCap_localField
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043CoreCapCylinderOutgoingFieldRead

end
end SourceAssemblyPart6

end P043SourceLocalInverseAssemblyPart2
