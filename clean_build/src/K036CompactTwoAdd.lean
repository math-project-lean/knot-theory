import K036IncomingScalarPair
import K036CompactTargetInputs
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

attribute [local instance] P043RotationCapTargetLinearity.p043LiteralTargetAdd
  P043RotationCapTargetLinearity.compactInTargetAdd

private def physicalPairAdd (first second : P036OriginalTargetDensity.OriginalNativeAnalyticChannel) :
    Add (first.TargetCore × second.TargetCore) := inferInstance

local instance twoInputAdd : Add (Input x d n S hS hAb anchor hn w D26 di mi dout mout) :=
  physicalPairAdd
    (P043IncomingPhysicalChannel.channel x d n hn S hS hAb anchor w.B D26 di mi)
    (P043OutgoingPhysical.channel x d n hn S hS hAb anchor w.B D26 dout mout)

theorem source_two_add (i : P043RotationCapSources.Index x d n) (z : E4) :
    (src (a+b)).two i z=(src a).two i z+(src b).two i z := by
  let f := fun (s : OutgoingCore) =>
    (P043RotationOutgoingPhysicalTargetSource.sourceSection
      x d n S hS hAb anchor hn w D26 dout mout pos hR s).two
  let incomingRead := fun (s : IncomingCore) =>
    (P043RotationIncomingTargetSource.sourceSection
      n x d S hS hAb anchor hn w pos hR D26 di mi s).two
  p053_kernel_application (cap_sum_add f incomingRead a b i z)
    [(fun q => P043RotationCapTargetLinearity.outgoing_two_add
      x d n S hS hAb anchor hn w D26 dout mout pos hR a.2 b.2 q z),
     (fun q => P043RotationCapTargetLinearity.incoming_two_add
      x d n S hS hAb anchor hn w D26 di mi pos hR a.1 b.1 q z)]

theorem full_two_add (i : Normalized809Index x d n S) (z : E4) :
    (fld (a+b)).two i z=(fld a).two i z+(fld b).two i z := by
  let weight := g ((normalized809Family x d n S hn w.Q.D7.charts.beta i).projection z)
  p053_kernel_application (cutoff_add_from_read weight
    (P043RotationCanonicalSection.canonicalTwo_add_of (src a) (src b) (src (a+b))
      (source_two_add x d n S hS hAb anchor hn w pos hR D26 di mi dout mout a b) i z)) []

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationCompactCapsTarget

end
end P043N04CompactTargetAssemblyPart3

end P043WholeTargetAssemblyPart1
