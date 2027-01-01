import P053KernelApplication
import K036CompactTargetAction
import K036IncomingScalarPair
import K036WholeScalarAddition
import K036WholeScalarAction
set_option linter.unusedSectionVars false

/-! Whole target assembly: complete original post-import bodies in closed scopes.
Compilation layout only; original public namespaces and statements are preserved. -/

/-! Preserved module: P043N04CompactTargetAssembly. -/
section P043WholeTargetAssemblyPart1
set_option maxErrors 1

/-! N04 compact target columns assembly. Each complete original helper body
is retained in its own closed section; public namespaces are unchanged. -/

/-! Cap-field linearity is independently checked in P043TargetCapFieldLinearity. -/

/-! Preserved helper module: P043RotationCompactCapsTargetLinear. -/
section P043N04CompactTargetAssemblyPart3

/-! Linearity of the actual same-Q two-cap scalar plus genuine SD2 target column. -/
noncomputable section
set_option quotPrecheck false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 600000
set_option maxRecDepth 8192
open Set Function
open scoped Topology ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationCompactCapsTarget
open Geometry.GG02.NormalizedFamily809 Geometry.GG26CanonicalFibre
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects ASDAdjoint ASDGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001
open ASDNormalConventions ASDCharacteristicNumbers
open P037OriginalSourceSections P037PairedNative P037Hodge P037BandFields P037PairedSourceMetric
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S) (anchor : Circle) (hn : 0<n)
  (w : P037SameWitness.Paired x d n S hn anchor)
  (pos : PositiveNormalConvention S) (hR : ReductionEndCondition S.bundle S.normalReduction)
  (D26 : GG26Data x d S hS hAb anchor) (di mi dout mout : ℝ)
attribute [local instance] k036CompactTargetTopology
local notation "QF" => originalCoefficientFamily x d n S hn anchor w hS hAb pos hR
local notation "g" => P043RotationPhysicalCutoff.gC x d n S hn anchor w.B

local notation "src" a => source x d n S hS hAb anchor hn w pos hR D26 di mi dout mout a.1 a.2
local notation "fld" a => full x d n S hS hAb anchor hn w pos hR D26 di mi dout mout a.1 a.2
local notation "out" a => core x d n S hS hAb anchor hn w pos hR D26 di mi dout mout a.1 a.2
variable (a b : Input x d n S hS hAb anchor hn w D26 di mi dout mout)

local notation "IncomingCore" =>
  (P043IncomingPhysicalChannel.channel x d n hn S hS hAb anchor w.B D26 di mi).TargetCore
local notation "OutgoingCore" =>
  (P043OutgoingPhysical.channel x d n hn S hS hAb anchor w.B D26 dout mout).TargetCore

section P043WholeCompactOriginalScalarActionCp655
attribute [local instance] p043WholeCompactOriginalInputSMulCp656
  P043RotationCapTargetLinearity.p043LiteralTargetSMul
  P043RotationCapTargetLinearity.p043WholeIncomingOriginalTargetSMulCp638

theorem source_scalar_smul (c : ℝ) (i : P043RotationCapSources.Index x d n) (z : E4) :
    (src (c•a)).scalar i z=c•(src a).scalar i z := by
  let f := fun (s : OutgoingCore) =>
    (P043RotationOutgoingPhysicalTargetSource.sourceSection
      x d n S hS hAb anchor hn w D26 dout mout pos hR s).scalar
  let incomingRead := fun (s : IncomingCore) =>
    (P043RotationIncomingTargetSource.sourceSection
      n x d S hS hAb anchor hn w pos hR D26 di mi s).scalar
  let scaled : Input x d n S hS hAb anchor hn w D26 di mi dout mout :=
    @SMul.smul ℝ _ (p043WholeCompactOriginalInputSMulCp656
      x d n S hS hAb anchor hn w D26 di mi dout mout) c a
  p053_kernel_application (cap_sum_smul f incomingRead a scaled c i z)
    [(fun q => P043RotationCapTargetLinearity.outgoing_scalar_smul
      x d n S hS hAb anchor hn w D26 dout mout pos hR c a.2 q z),
     (fun q => P043RotationCapTargetLinearity.incoming_scalar_smul
      x d n S hS hAb anchor hn w D26 di mi pos hR c a.1 q z)]

theorem full_scalar_smul (c : ℝ) (i : Normalized809Index x d n S) (z : E4) :
    (fld (c•a)).scalar i z=c•(fld a).scalar i z := by
  let scaled : Input x d n S hS hAb anchor hn w D26 di mi dout mout :=
    @SMul.smul ℝ _ (p043WholeCompactOriginalInputSMulCp656
      x d n S hS hAb anchor hn w D26 di mi dout mout) c a
  let weight := g ((normalized809Family x d n S hn w.Q.D7.charts.beta i).projection z)
  p053_kernel_application (cutoff_smul_from_read weight c
    (P043RotationCanonicalSection.canonicalScalar_smul_of (src a) (src scaled) c
      (source_scalar_smul x d n S hS hAb anchor hn w pos hR D26 di mi dout mout a c) i z)) []

end P043WholeCompactOriginalScalarActionCp655

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationCompactCapsTarget

end
end P043N04CompactTargetAssemblyPart3

end P043WholeTargetAssemblyPart1
