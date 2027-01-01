import P043CapOutgoingFieldRead
import P043OriginalProductCores
import P053N12OriginalActualChannels
import P043CoreCapCylinderPhysicalTarget
import P043SourceCapsAssembly
import P043OutgoingPositiveMetricReadback
import P043N04OriginalTargetLinearityPrefixAssembly
import P043OriginalIncomingPhysicalTarget
import P043OriginalOutgoingPhysicalForward
import P043N04OriginalTargetFieldProofAssembly

set_option linter.unusedSectionVars false

/-! Fixed original target ordered-two linearity prefix. The four original public
statements retain their original namespace, physical carriers, and parents.
This module is required by P043RotationWholeTargetMaps; it is not a whole-task pass. -/

/-! Preserved module: P043N04CompactTargetAssembly. -/
section P043WholeTargetAssemblyPart1
set_option maxErrors 1

/-! N04 compact target columns assembly. Each complete original helper body
is retained in its own closed section; public namespaces are unchanged. -/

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

/-! Private proofs use the existing guarded primitive B projection of this same
original witness. Public aliases below retain every original literal w.B binder. -/
section P043PrimitiveTargetProofs
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S) (anchor : Circle) (hn : 0<n)
  (w : P037SameWitness.Paired x d n S hn anchor) (D26 : GG26Data x d S hS hAb anchor)
local notation "N" => ActualOutgoingAuxiliaryNativeCap x d n hn
local notation "CS" => P037OutgoingAtlas.chartedSpace x d n hn S anchor (p043_linear_original_B% w)
local notation "V" => InitialFibre x d S hS hAb anchor
local instance : NormedAddCommGroup V := P043InitialFibreInstances.normed x d S hS hAb anchor
local instance : InnerProductSpace ℝ V := P043InitialFibreInstances.inner x d S hS hAb anchor
local instance : T2Space N := outgoingNativeAuxiliary_hausdorff x d n hn
local notation "C" => P043OutgoingPhysical.oldCharts x d n hn S anchor (p043_linear_original_B% w) hS
local notation "cover" => P043OutgoingPhysical.oldCharts_cover x d n hn S anchor (p043_linear_original_B% w) hS
local notation "Cs" => P043OutgoingPhysical.charts x d n hn S anchor (p043_linear_original_B% w) hS
local notation "D" => P043OutgoingPhysical.coverData x d n hn S anchor (p043_linear_original_B% w) hS
local notation "G" => outgoingCapFiniteDiffeomorph x d S hS anchor hn (p043_linear_original_B% w)
local notation "zeroLaw" => P043OutgoingPhysical.base_zero x d n hn S anchor (p043_linear_original_B% w) hS
local notation "addLaw" => P043OutgoingPhysical.base_add x d n hn S anchor (p043_linear_original_B% w) hS
local notation "orbitLaw" => P043OutgoingPhysical.base_orbit_type x d n hn S anchor (p043_linear_original_B% w) hS

variable (delta mu : ℝ)
local notation "OC" => P043OutgoingPhysical.channel x d n hn S hS hAb anchor (p043_linear_original_B% w) D26 delta mu
local notation "IC" => P043IncomingPhysicalChannel.channel x d n hn S hS hAb anchor (p043_linear_original_B% w) D26 delta mu
local notation "param" => P043RotationOutgoingCapParameter.parameter x d n hn S anchor (p043_linear_original_B% w) hS

private theorem p043Primitive_outgoing_orderedTwo_add (s t : (OC).TargetCore) :
    P043RotationOutgoingPhysicalTargetSource.orderedTwo x d n S hS hAb anchor hn w D26 delta mu (s+t)=
      P043RotationOutgoingPhysicalTargetSource.orderedTwo x d n S hS hAb anchor hn w D26 delta mu s+
      P043RotationOutgoingPhysicalTargetSource.orderedTwo x d n S hS hAb anchor hn w D26 delta mu t := by
  letI := CS
  p053_kernel_application ((NativeTargetJets.alternatingCoreToOrdered (OC).alternating2 ((OC).ordered 2)).map_add s.2.val t.2.val) []

private theorem p043Primitive_outgoing_orderedTwo_smul (c : ℝ) (s : (OC).TargetCore) :
    P043RotationOutgoingPhysicalTargetSource.orderedTwo x d n S hS hAb anchor hn w D26 delta mu (c•s)=
      c•P043RotationOutgoingPhysicalTargetSource.orderedTwo x d n S hS hAb anchor hn w D26 delta mu s := by
  letI := CS
  p053_kernel_application ((NativeTargetJets.alternatingCoreToOrdered (OC).alternating2 ((OC).ordered 2)).map_smul c s.2.val) []

private theorem p043Primitive_outgoing_oldTwo_add (s t : (OC).TargetCore) :
    P043RotationOutgoingPhysicalTargetSource.oldTwo x d n S hS hAb anchor hn w D26 delta mu (s+t)=
      P043RotationOutgoingPhysicalTargetSource.oldTwo x d n S hS hAb anchor hn w D26 delta mu s+
      P043RotationOutgoingPhysicalTargetSource.oldTwo x d n S hS hAb anchor hn w D26 delta mu t := by
  have hOrdered := p043Primitive_outgoing_orderedTwo_add x d n S hS hAb anchor hn w D26 delta mu s t
  have hLift := congrArg
    (P043RotationOutgoingPhysicalSource.oldCore (r := 2) x d n S hS hAb anchor hn w D26)
    hOrdered
  have hCore := P043RotationCapSourceLinearity.oldCore_add (r := 2)
    x d n S hS hAb anchor hn w D26
    (P043RotationOutgoingPhysicalTargetSource.orderedTwo x d n S hS hAb anchor hn w D26 delta mu s)
    (P043RotationOutgoingPhysicalTargetSource.orderedTwo x d n S hS hAb anchor hn w D26 delta mu t)
  p053_kernel_application (hLift.trans hCore) []

private theorem p043Primitive_outgoing_oldTwo_smul (c : ℝ) (s : (OC).TargetCore) :
    P043RotationOutgoingPhysicalTargetSource.oldTwo x d n S hS hAb anchor hn w D26 delta mu (c•s)=
      c•P043RotationOutgoingPhysicalTargetSource.oldTwo x d n S hS hAb anchor hn w D26 delta mu s := by
  have hOrdered := p043Primitive_outgoing_orderedTwo_smul x d n S hS hAb anchor hn w D26 delta mu c s
  have hLift := congrArg
    (P043RotationOutgoingPhysicalSource.oldCore (r := 2) x d n S hS hAb anchor hn w D26)
    hOrdered
  have hCore := P043RotationCapSourceLinearity.oldCore_smul (r := 2)
    x d n S hS hAb anchor hn w D26 c
    (P043RotationOutgoingPhysicalTargetSource.orderedTwo x d n S hS hAb anchor hn w D26 delta mu s)
  p053_kernel_application (hLift.trans hCore) []

/-! The primitive prefix is checked as its own module. The four original public
literal propositions are preserved separately for P043TargetLiteralTwoLinearity. -/
#print axioms p043Primitive_outgoing_orderedTwo_add
#print axioms p043Primitive_outgoing_orderedTwo_smul
#print axioms p043Primitive_outgoing_oldTwo_add
#print axioms p043Primitive_outgoing_oldTwo_smul

end P043PrimitiveTargetProofs

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationCapTargetLinearity

end
end P043N04CompactTargetAssemblyPart1
end P043WholeTargetAssemblyPart1
