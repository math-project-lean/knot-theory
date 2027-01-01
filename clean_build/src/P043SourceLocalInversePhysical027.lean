import P043CapOutgoingFieldRead
import P043SourceLocalInversePhysicalEndsAssembly

set_option linter.unusedSectionVars false

/-! Exact preserved original physical-end section; every remaining section is mandatory in the final aggregator. -/

section P043SourceLocalInverseAssemblyPart2
set_option maxErrors 1 -- P043_MINIMAL_INVERSE_INSTRUMENTATION

section SourceAssemblyPart5

/-! The physical outgoing core and its preserved signed lift have exactly
the same ordered full-native readback. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 260000
set_option synthInstance.maxHeartbeats 300000
set_option maxRecDepth 8192
open Set Function Manifold
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationCapPhysicalReadbacks
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceOpenCollarGluing
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment
open Geometry.GG02 Geometry.GG02.Outgoing809 Geometry.GG02.NormalizedFamily809
open Geometry.GG26CanonicalFibre GG40OutgoingAuxiliary Geometry.GG40OutgoingAuxiliary
open P037OriginalFlat P037ActualNative P043RotationOutgoingPhysicalSource
open P039FlatSignedSource P043RotationNativeCoordinates
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S) (anchor : Circle) (hn : 0<n)
  (w : P037SameWitness.Paired x d n S hn anchor) (D26 : GG26Data x d S hS hAb anchor)
local notation "N" => ActualOutgoingAuxiliaryNativeCap x d n hn
local notation "CS" => P037OutgoingAtlas.chartedSpace x d n hn S anchor w.B
local instance : T2Space N := outgoingNativeAuxiliary_hausdorff x d n hn
local notation "C" => P043OutgoingPhysical.oldCharts x d n hn S anchor w.B hS
local notation "cv" => P043OutgoingPhysical.oldCharts_cover x d n hn S anchor w.B hS
local notation "Cs" => P043OutgoingPhysical.charts x d n hn S anchor w.B hS
local notation "D" => P043OutgoingPhysical.coverData x d n hn S anchor w.B hS
local notation "G" => outgoingCapFiniteDiffeomorph x d S hS anchor hn w.B
local notation "zeroLaw" => P043OutgoingPhysical.base_zero x d n hn S anchor w.B hS
local notation "addLaw" => P043OutgoingPhysical.base_add x d n hn S anchor w.B hS
local notation "orbitLaw" => P043OutgoingPhysical.base_orbit_type x d n hn S anchor w.B hS

p043_incoming_canonical_observe "physical_ends_027"
theorem outgoing_oldCore_injective {r : ℕ} :
    Injective (oldCore x d n S hS hAb anchor hn w D26 (r:=r)) := by
  letI := CS
  intro s t h
  have hl : (P043RotationLocalCore.fromQuotient x d S hS hAb anchor D26 (𝓡 4) Cs G D s).val=
      (P043RotationLocalCore.fromQuotient x d S hS hAb anchor D26 (𝓡 4) Cs G D t).val :=
    (P043RotationRestrictedCore.equivalence x d S hS hAb anchor (𝓡 4) C cv G
      zeroLaw addLaw orbitLaw).symm.injective h
  exact (P043RotationLocalCore.equivalence x d S hS hAb anchor D26 (𝓡 4) Cs G D).symm.injective
    (Subtype.ext hl)

#print axioms outgoing_oldCore_injective
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationCapPhysicalReadbacks

end
end SourceAssemblyPart5

end P043SourceLocalInverseAssemblyPart2
