import P043SourceCapsAssembly
import P043SourceIncomingCanonicalReadPrefix

/-! Exact original local inverse helper sections; column candidate requiring independent qualification.
The original public statements, proof bytes, namespaces, local instances and options are retained. -/


section P043SourceLocalInverseAssemblyPart2
set_option maxErrors 1 -- P043_MINIMAL_INVERSE_INSTRUMENTATION

/-! Original helper P043OriginalIncomingPhysicalInverse; exact post-import bytes follow. -/
section SourceAssemblyPart1

/-! The actual incoming A-to-cylinder source column on the literal N01
physical quotient channel, with the unchanged signed original core. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 300000
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043OriginalIncomingPhysicalInverse
open KnotHolonomy.ContractRevision20261109.SourceActualCapSphereRegularity (SphereTimeModel)
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment
open Geometry.GG26CanonicalFibre Geometry.GG41Original
open P037OriginalFlat P037SameWitness P037ActualNative P039FlatSignedSource
open P043RotationNativeCoordinates P043OriginalIncomingInverseGeometry
open KnotHolonomy.P002I02 KnotHolonomy.P036OriginalNativePhysicalCore
open P026Ordinary
open KnotHolonomy.FullContracts20261013.ASDCharacteristicNumbers
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : AbelianBoundary S) (pos : ASDNormalConventions.PositiveNormalConvention S)
  (anchor : Circle) (hR : ReductionEndCondition S.bundle S.normalReduction)
  (tau : capAttachmentTimeOpen x d) (hn : 0<n) (w : Paired x d n S hn anchor)
  (D26 : GG26Data x d S hS hAb anchor)
local notation "J" => SphereTimeModel
local notation "C" => P043IncomingCylinderAtlas.oldCharts
local notation "cv" => P043IncomingCylinderAtlas.oldCharts_cover
local notation "F" => incomingCylinderFiniteDiffeomorph n
local notation "channel" => P043IncomingCylinderChannel.channel x d n hn S hS hAb anchor w.B D26

p043_incoming_canonical_observe "physical_ends_000"
def cylinderEquivalence (delta mu : ℝ) :
    SignedCore x d S hS hAb anchor D26 J C cv F≃ₗ[ℝ](channel delta mu).SourceCore :=
  P043OriginalIncomingPhysicalForward.cylinderEquivalence x d n S hS hAb anchor hn w D26 delta mu

p043_incoming_canonical_observe "physical_ends_001"
def liftCore (delta mu : ℝ) :
    (channel delta mu).SourceCore→ₗ[ℝ]OrderedCore x d S hS hAb anchor J C cv 1 :=
  (signedInclusion x d S hS hAb anchor D26 J C cv F).comp
    (cylinderEquivalence x d n S hS hAb anchor hn w D26 delta mu).symm.toLinearMap

p043_incoming_canonical_observe "physical_ends_002"
theorem liftCore_signed (delta mu : ℝ) (s : (channel delta mu).SourceCore) :
    OrderedSigned x d S hS hAb anchor D26 J C cv F
      (liftCore x d n S hS hAb anchor hn w D26 delta mu s) :=
  signedInclusion_signed x d S hS hAb anchor D26 J C cv F
    ((cylinderEquivalence x d n S hS hAb anchor hn w D26 delta mu).symm s)

variable (R1 : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S)
  (originalNativeAdjoint S) 1)

p043_incoming_canonical_observe "physical_ends_003"
def sourceLinear (delta mu : ℝ) :
    (channel delta mu).SourceCore→ₗ[ℝ]OriginalCore S 1 R1 :=
  (P043OriginalIncomingInverseCore.sourceLinear x d n S hS hAb pos anchor hR tau hn w D26 R1).comp
    (cylinderEquivalence x d n S hS hAb anchor hn w D26 delta mu).symm.toLinearMap

section
p043_incoming_canonical_observe "physical_ends_004_whole_private"
private def p043IncomingPhysicalReadWhole (delta mu : ℝ) (s : (channel delta mu).SourceCore) :=
  P043OriginalIncomingInverseCore.sourceLinear_physical x d n S hS hAb pos anchor hR tau hn w D26 R1
    ((cylinderEquivalence x d n S hS hAb anchor hn w D26 delta mu).symm s)
end

p043_incoming_canonical_observe "physical_ends_004"
theorem sourceLinear_physical :
    p043_inverse_whole_constant_type% (@p043IncomingPhysicalReadWhole.{u}) :=
  @p043IncomingPhysicalReadWhole.{u}

p043_incoming_canonical_observe "physical_ends_004_whole_original_guard"
run_cmd do
  let privateInfo ← Lean.getConstInfo ``p043IncomingPhysicalReadWhole
  let publicInfo ← Lean.getConstInfo ``sourceLinear_physical
  let publicValue ← match publicInfo with
    | .thmInfo info => pure info.value
    | _ => throwError "Original incoming physical readback must remain a theorem"
  unless publicInfo.type == privateInfo.type && publicInfo.levelParams == privateInfo.levelParams do
    throwError "Incoming physical readback changed the complete private type or universes"
  unless publicValue.consumeMData == Lean.Expr.const privateInfo.name
      (privateInfo.levelParams.map Lean.Level.param) do
    throwError "Incoming physical readback is not the exact unapplied ordinary supplier proof"
  let expectedNames : Array String :=
    #["x", "d", "n", "", "S", "hS", "hAb", "pos", "anchor", "hR", "tau", "hn", "w", "D26", "R1", "delta", "mu", "s"]
  let mut rest := publicInfo.type
  for index in [:expectedNames.size] do
    let .forallE name type body binderInfo := rest.consumeMData
      | throwError "Incoming physical readback lost an original parameter"
    if index == 3 then
      unless binderInfo == Lean.BinderInfo.instImplicit && type.getAppFn.isConstOf ``NeZero &&
          type.getAppArgs.size == 3 && type.getAppArgs.back! == Lean.Expr.bvar 0 do
        throwError "Incoming physical readback changed the original NeZero n"
    else
      unless name == Lean.Name.mkSimple expectedNames[index]! && binderInfo == Lean.BinderInfo.default do
        throwError "Incoming physical readback changed original binder name, order or kind"
    rest := body
  unless rest.consumeMData.getAppFn.isConstOf ``Eq && rest.consumeMData.getAppArgs.size == 3 do
    throwError "Incoming physical readback lost the original equality conclusion"
  pure ()

p043_incoming_canonical_observe "physical_ends_004_original_full_type_readback"
#check (@sourceLinear_physical.{u} :
    ∀ (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]
      (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
      (hAb : AbelianBoundary S) (pos : ASDNormalConventions.PositiveNormalConvention S)
      (anchor : Circle) (hR : ReductionEndCondition S.bundle S.normalReduction)
      (tau : capAttachmentTimeOpen x d) (hn : 0<n) (w : Paired x d n S hn anchor)
      (D26 : GG26Data x d S hS hAb anchor)
      (R1 : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S)
        (originalNativeAdjoint S) 1)
      (delta mu : ℝ)
      (s : (P043IncomingCylinderChannel.channel x d n hn S hS hAb anchor w.B D26 delta mu).SourceCore),
      physicalTensor S R1 (sourceLinear x d n S hS hAb pos anchor hR tau hn w D26 R1 delta mu s)=
        P043OriginalIncomingInverseTensor.tensor x d n S hS hAb anchor hR tau hn w.B
          (liftCore x d n S hS hAb anchor hn w D26 delta mu s))
#print axioms p043IncomingPhysicalReadWhole


end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043OriginalIncomingPhysicalInverse

end
end SourceAssemblyPart1
end P043SourceLocalInverseAssemblyPart2
