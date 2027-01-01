import P053KernelApplication
import P043RotationCompactOriginalLinearitySupport


/-! The same original compact source map, using separately checked actual linearity laws. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 300000
set_option maxRecDepth 8192
open Set Function
open scoped Topology ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationCompactOriginal
open Geometry.GG02 Geometry.GG02.NormalizedFamily809 GG28Construction
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects ASDAdjoint ASDGeometry ASDCharacteristicNumbers
open KnotHolonomy.FullContracts20261013.ASDNormalConventions
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001
open KnotHolonomy.P002I02 KnotHolonomy.P036OriginalNativePhysicalCore
open P037OriginalSourceSections P037PairedNative P037SameWitness
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hn : 0<n) [NeZero n]
  (anchor : Circle) (w : Paired x d n S hn anchor)
  (hS : S.GeometryConditions) (hAb : EndpointIndexContracts.AbelianBoundary S)
  (pos : PositiveNormalConvention S) (hR : ReductionEndCondition S.bundle S.normalReduction)
local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
local notation "D" => P026Original.ofOriginal x d n S hS hAb pos anchor hn (p043_linear_original_Q% w) hR
local notation "Dnative" => P026Original.ofOriginal x d n S hS hAb pos anchor hn (p043_linear_original_Q% w) hR
local notation "e" => selectedCoordinates x d n S hS hAb anchor hn w.Q.D7
local notation "NativeSelectedCore" =>
  P043RotationSelectedCore.Core x d n S hS hAb anchor hn (p043_linear_original_Q% w).D7
    (D).D28 (D).D29

variable (R : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S)
    (originalNativeAdjoint S) 1)

-- P043_THIN_DURABLE_BOUNDARY_BEGIN linear:definition_begin
-- P043_THIN_DURABLE_BOUNDARY_END linear:definition_begin
def linear : OriginalCore S 1 R →ₗ[ℝ] NativeSelectedCore := by
  p053_kernel_application
    (@bundleOriginalCoreLinearMap (OriginalCore S 1 R) NativeSelectedCore)
    [Submodule.addCommMonoid (OriginalCore S 1 R), Submodule.module (OriginalCore S 1 R),
     Submodule.addCommMonoid NativeSelectedCore, Submodule.module NativeSelectedCore,
     core x d n S hn anchor w hS hAb pos hR R,
     core_add x d n S hn anchor w hS hAb pos hR R,
     core_smul x d n S hn anchor w hS hAb pos hR R]

-- P043_THIN_DURABLE_BOUNDARY_BEGIN linear:after_definition_command
-- P043_THIN_DURABLE_BOUNDARY_END linear:after_definition_command
#print axioms linear
-- P043_THIN_DURABLE_BOUNDARY_BEGIN linear:ordinary_original_api_begin
-- P043_THIN_DURABLE_BOUNDARY_END linear:ordinary_original_api_begin
-- P043_THIN_DURABLE_BOUNDARY_BEGIN linear:ordinary_original_api_checked
-- P043_THIN_DURABLE_BOUNDARY_END linear:ordinary_original_api_checked
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationCompactOriginal

-- P043_THIN_DURABLE_BOUNDARY_BEGIN linear:all_local_audit_begin
-- P043_THIN_DURABLE_BOUNDARY_END linear:all_local_audit_begin
-- No private/generated/kind filtering: audit every local stored declaration.
run_cmd do
  let env := (← Lean.getEnv).setExporting false
  let infos ← env.getLocalConstantInfos (skipTheoremSubDecls := false)
  unless !infos.isEmpty do throwError "No local declarations found for complete axiom audit"
  let allowed : Array Lean.Name := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut badNames : Array Lean.Name := #[]
  for ci in infos do
    let axs ← Lean.collectAxioms ci.name
    let bad := axs.filter (fun a => !allowed.contains a)
    let record := Lean.Json.mkObj [
      ("declaration", Lean.toJson ci.name.toString),
      ("axioms", Lean.toJson (axs.toList.map Lean.Name.toString)),
      ("forbidden", Lean.toJson (bad.toList.map Lean.Name.toString))]
    IO.println ("P043_ALL_LOCAL_AXIOMS " ++ record.compress)
    if !bad.isEmpty then badNames := badNames.push ci.name
  IO.println ("P043_ALL_LOCAL_COUNT " ++ toString infos.size)
  unless badNames.isEmpty do
    throwError "Forbidden recursive axioms in local declarations: {badNames}"
  IO.println "P043_ALL_LOCAL_AXIOMS_OK"
