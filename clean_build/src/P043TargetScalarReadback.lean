import P043OriginalProductCores
import P053N12OriginalActualChannels
import P043CoreCapCylinderPhysicalTarget
import P043CapOutgoingFieldRead
import P043SourceCapsAssembly
import P043N04OriginalTargetLinearityPrefixAssembly
import P043OriginalOutgoingPhysicalForward
import P043OriginalIncomingPhysicalTarget
import P043N04CapTargetAssembly
import P043N04OriginalTargetFieldProofAssembly

set_option linter.unusedSectionVars false

/-! Exact outgoing scalar readback, fixed separately for the original N04 target.
This module retains the original context and the actual sourceSection projection. -/

set_option maxErrors 1

/-! Preserved helper module: P043RotationCapTargetLinearity. -/
section P043N04CompactTargetAssemblyPart1


/-! Linearity of both literal physical cap SOURCE producers. The outgoing
restriction inverse and finite quotient inverse keep the same native values. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 180000
set_option synthInstance.maxHeartbeats 300000
set_option maxRecDepth 8192
open Set Function Manifold
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationCapTargetLinearity
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint
open ASDNormalConventions ASDCharacteristicNumbers
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceOpenCollarGluing
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment SourceActualIncomingUnknotCollar001
open Geometry.GG02 Geometry.GG02.Outgoing809 Geometry.GG02.NormalizedFamily809
open Geometry.GG26CanonicalFibre GG40OutgoingAuxiliary Geometry.GG40OutgoingAuxiliary
open P037OriginalFlat P037ActualNative P043RotationOutgoingPhysicalSource
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S) (anchor : Circle) (hn : 0<n)
  (w : P037SameWitness.Paired x d n S hn anchor) (D26 : GG26Data x d S hS hAb anchor)
local notation "N" => ActualOutgoingAuxiliaryNativeCap x d n hn
local notation "CS" => P037OutgoingAtlas.chartedSpace x d n hn S anchor w.B
local notation "V" => InitialFibre x d S hS hAb anchor
local instance : NormedAddCommGroup V := P043InitialFibreInstances.normed x d S hS hAb anchor
local instance : InnerProductSpace ℝ V := P043InitialFibreInstances.inner x d S hS hAb anchor
local instance : T2Space N := outgoingNativeAuxiliary_hausdorff x d n hn
local notation "C" => P043OutgoingPhysical.oldCharts x d n hn S anchor w.B hS
local notation "cover" => P043OutgoingPhysical.oldCharts_cover x d n hn S anchor w.B hS
local notation "Cs" => P043OutgoingPhysical.charts x d n hn S anchor w.B hS
local notation "D" => P043OutgoingPhysical.coverData x d n hn S anchor w.B hS
local notation "G" => outgoingCapFiniteDiffeomorph x d S hS anchor hn w.B
local notation "zeroLaw" => P043OutgoingPhysical.base_zero x d n hn S anchor w.B hS
local notation "addLaw" => P043OutgoingPhysical.base_add x d n hn S anchor w.B hS
local notation "orbitLaw" => P043OutgoingPhysical.base_orbit_type x d n hn S anchor w.B hS

variable (delta mu : ℝ)
local notation "OC" => P043OutgoingPhysical.channel x d n hn S hS hAb anchor w.B D26 delta mu
local notation "IC" => P043IncomingPhysicalChannel.channel x d n hn S hS hAb anchor w.B D26 delta mu
local notation "param" => P043RotationOutgoingCapParameter.parameter x d n hn S anchor w.B hS


variable (pos : PositiveNormalConvention S) (hR : ReductionEndCondition S.bundle S.normalReduction)
local notation "os" s => P043RotationOutgoingPhysicalTargetSource.sourceSection
  x d n S hS hAb anchor hn w D26 delta mu pos hR s
local notation "is" s => P043RotationIncomingTargetSource.sourceSection
  n x d S hS hAb anchor hn w pos hR D26 delta mu s

/-- The exact scalar projection of the already checked original outgoing source. -/
theorem outgoing_scalar_read (s : (OC).TargetCore) (q : actual962FullPiece x d n) :
    (os s).scalar q =
      P043RotationOutgoingTensorSource.scalar x d n S hS hAb anchor hn w
        (oldCore x d n S hS hAb anchor hn w D26 s.1) q := by
  letI := CS
  rfl

#print axioms outgoing_scalar_read

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationCapTargetLinearity

end
end P043N04CompactTargetAssemblyPart1
