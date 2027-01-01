import K036CompactTwoAdd
import K036CompactScalarAdd
import K036CompactTwoSMul
import K036CompactScalarSMul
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

attribute [local instance] twoInputAdd
  P043RotationCapTargetLinearity.p043LiteralTargetAdd
  P043RotationCapTargetLinearity.compactInTargetAdd

set_option maxHeartbeats 2500000 in
/-- The scalar action on the same selected target core. -/
abbrev p043CompactSelectedTargetExactHSMul :
    HSMul ℝ (P043RotationSelectedTarget.TargetCore x d n S hS hAb anchor hn w pos hR)
      (P043RotationSelectedTarget.TargetCore x d n S hS hAb anchor hn w pos hR) :=
  p043_compact_original_target_dictionary%
    (P043RotationSelectedTarget.core_smul_of x d n S hS hAb anchor hn w pos hR)

attribute [local instance] p043CompactSelectedTargetExactHSMul

theorem core_smul (c : ℝ) : (out (c•a))=c•(out a) := by
  let scaled : Input x d n S hS hAb anchor hn w D26 di mi dout mout :=
    @SMul.smul ℝ _ (p043WholeCompactOriginalInputSMulCp656
      x d n S hS hAb anchor hn w D26 di mi dout mout) c a
  p053_kernel_application (P043RotationSelectedTarget.core_smul_of x d n S hS hAb anchor hn w pos hR)
    [(fld a), (fld scaled),
     (scalar_smooth x d n S hS hAb anchor hn w pos hR D26 di mi dout mout (a).1 (a).2),
     (scalar_smooth x d n S hS hAb anchor hn w pos hR D26 di mi dout mout scaled.1 scaled.2),
     (two_smooth x d n S hS hAb anchor hn w pos hR D26 di mi dout mout (a).1 (a).2),
     (two_smooth x d n S hS hAb anchor hn w pos hR D26 di mi dout mout scaled.1 scaled.2),
     (two_selfDual x d n S hS hAb anchor hn w pos hR D26 di mi dout mout (a).1 (a).2),
     (two_selfDual x d n S hS hAb anchor hn w pos hR D26 di mi dout mout scaled.1 scaled.2),
     c,
     (full_scalar_smul x d n S hS hAb anchor hn w pos hR D26 di mi dout mout a c),
     (full_two_smul x d n S hS hAb anchor hn w pos hR D26 di mi dout mout a c)]

end P043WholeCompactOriginalScalarActionCp655

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationCompactCapsTarget

end
end P043N04CompactTargetAssemblyPart3

end P043WholeTargetAssemblyPart1
