import P043RotationOutgoingCapSource
import P043RotationRestrictedSigned
import P053E29OriginalLocalCore
import P043OutgoingPhysicalChannel

set_option linter.unusedSectionVars false

-- P043_SPLIT_OBSERVATION_BEGIN base.imports_loaded
-- P043_SPLIT_OBSERVATION_END base.imports_loaded

/-! The actual physical outgoing channel core supplies its full original
outgoing SOURCE section. Signed covariance is derived from the finite
quotient core and the proved restriction inverse; it is not an input. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 200000
open Set Function Filter Topology Manifold
open scoped Topology ContDiff Manifold

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationOutgoingPhysicalSource
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint
open ASDNormalConventions ASDCharacteristicNumbers
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceOpenCollarGluing
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment
open Geometry.GG02 Geometry.GG02.Outgoing809 Geometry.GG02.NormalizedFamily809
open Geometry.GG02.OriginalWeight809 Geometry.GG02.Reentry983 Geometry.GG02.Reentry1002
open GG40OutgoingAuxiliary Geometry.GG40OutgoingAuxiliary Geometry.GG26CanonicalFibre
open P037OriginalFlat P037OriginalSourceSections P037PairedNative P037ActualNative
open P043RotationNativeCoordinates

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]
  (S : ASDSetup.Raw.{u} d.disk n x.omega)
  (hS : S.GeometryConditions) (hAb : EndpointIndexContracts.AbelianBoundary S)
  (anchor : Circle) (hn : 0<n)
  (w : P037SameWitness.Paired x d n S hn anchor)
  (D26 : GG26Data x d S hS hAb anchor)
local notation "N" => ActualOutgoingAuxiliaryNativeCap x d n hn
local notation "CS" => P037OutgoingAtlas.chartedSpace x d n hn S anchor w.B
local instance : T2Space N := outgoingNativeAuxiliary_hausdorff x d n hn
local instance : TopologicalSpace
    (SourceActualTwoCapGluing001.ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
local notation "C" => P043OutgoingPhysical.oldCharts x d n hn S anchor w.B hS
local notation "cover" => P043OutgoingPhysical.oldCharts_cover x d n hn S anchor w.B hS
local notation "Cs" => P043OutgoingPhysical.charts x d n hn S anchor w.B hS
local notation "D" => P043OutgoingPhysical.coverData x d n hn S anchor w.B hS
local notation "G" => outgoingCapFiniteDiffeomorph x d S hS anchor hn w.B
local notation "zeroLaw" => P043OutgoingPhysical.base_zero x d n hn S anchor w.B hS
local notation "addLaw" => P043OutgoingPhysical.base_add x d n hn S anchor w.B hS
local notation "orbitLaw" => P043OutgoingPhysical.base_orbit_type x d n hn S anchor w.B hS
local notation "QC" q => P043RotationLocalCore.QuotientCore x d S hS hAb anchor D26 (𝓡 4) Cs G D q

-- P043_SPLIT_OBSERVATION_BEGIN base.QuotientCapCore.before
-- P043_SPLIT_OBSERVATION_END base.QuotientCapCore.before

abbrev QuotientCapCore (q : ℕ) :=
  letI := CS
  QC q

-- P043_SPLIT_OBSERVATION_BEGIN base.QuotientCapCore.after
-- P043_SPLIT_OBSERVATION_END base.QuotientCapCore.after

-- P043_SPLIT_OBSERVATION_BEGIN base.oldCore.before
-- P043_SPLIT_OBSERVATION_END base.oldCore.before

def oldCore {r : ℕ} (s : QuotientCapCore x d n S hS hAb anchor hn w D26 r) :
    P043RotationOutgoingCapSource.CapCore x d n S hS hAb anchor hn w r := by
  letI := CS
  exact P043RotationRestrictedCore.lift x d S hS hAb anchor (𝓡 4) C cover G zeroLaw addLaw orbitLaw
    (P043RotationLocalCore.fromQuotient x d S hS hAb anchor D26 (𝓡 4) Cs G D s).val

-- P043_SPLIT_OBSERVATION_BEGIN base.oldCore.after
-- P043_SPLIT_OBSERVATION_END base.oldCore.after

-- P043_SPLIT_OBSERVATION_BEGIN base.oldCore_signed.before
-- P043_SPLIT_OBSERVATION_END base.oldCore_signed.before

theorem oldCore_signed {r : ℕ} (s : QuotientCapCore x d n S hS hAb anchor hn w D26 r) :
    P043RotationOutgoingCapSource.CapSigned x d n S hS hAb anchor hn w D26
      (oldCore x d n S hS hAb anchor hn w D26 s) := by
  letI := CS
  exact P043RotationRestrictedCore.lift_signed x d S hS hAb anchor D26 (𝓡 4) C cover G
    zeroLaw addLaw orbitLaw
    (P043RotationLocalCore.fromQuotient x d S hS hAb anchor D26 (𝓡 4) Cs G D s).val
    (P043RotationLocalCore.fromQuotient x d S hS hAb anchor D26 (𝓡 4) Cs G D s).property

-- P043_SPLIT_OBSERVATION_BEGIN base.oldCore_signed.after
-- P043_SPLIT_OBSERVATION_END base.oldCore_signed.after

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationOutgoingPhysicalSource
end
