import P053KernelApplication
import P043N04OriginalTargetLinearityPrefixAssembly

set_option linter.unusedSectionVars false

set_option maxErrors 1

/-! Preserved helper module: P043RotationSelectedTargetLinearity. -/
section P043N04OriginalTargetAssemblyPart5


/-! Pointwise linearity of the actual scalar and genuine SD2 compact target. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 300000
set_option synthInstance.maxHeartbeats 300000
set_option maxRecDepth 8192
open Set Function
open scoped Topology ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationSelectedTarget
open Geometry.GG02.NormalizedFamily809 GG28Construction
open P026FullBundle P026FullFamilyGroupoid P026SelectedFamilyBundle
open P037OriginalSourceSections P043RotationFullOrderedSection
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects ASDAdjoint ASDGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001 SourceActualTwoCapCompact001
open ASDNormalConventions ASDCharacteristicNumbers P026OriginalContext
open P030ExactHodge P037Hodge P037BandFields P037PairedSourceMetric
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega)
  (hS : S.GeometryConditions) (hAb : EndpointIndexContracts.AbelianBoundary S)
  (anchor : Circle) (hn : 0<n) (w : P037SameWitness.Paired x d n S hn anchor)
  (pos : PositiveNormalConvention S) (hR : ReductionEndCondition S.bundle S.normalReduction)
attribute [local instance] KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationSelectedTarget.selectedTargetAttachmentTopology
attribute [local instance] KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationSelectedTarget.selectedTargetAttachmentCompactSpace
local notation "P" => P026Original.ofOriginal x d n S hS hAb pos anchor hn (p043_linear_original_Q% w) hR
local notation "QF" => P037PairedNative.originalCoefficientFamily x d n S hn anchor w hS hAb pos hR
local notation "F" => selectedFibre x d n S hS hAb anchor hn (p043_linear_original_Q% w).D7
local notation "e" => selectedCoordinates x d n S hS hAb anchor hn (p043_linear_original_Q% w).D7

variable (s t u : SourceSection x d n S hn (p043_linear_original_Q% w).D7.charts.beta
    (P037PairedNative.originalCoefficientFamily x d n S hn anchor w hS hAb pos hR)
    (Normalized809Index x d n S) id)
  (hs0 : SmoothScalar x d n S hS hAb anchor hn w pos hR s)
  (ht0 : SmoothScalar x d n S hS hAb anchor hn w pos hR t)
  (hu0 : SmoothScalar x d n S hS hAb anchor hn w pos hR u)
  (hs2 : SmoothTwo x d n S hS hAb anchor hn w pos hR s)
  (ht2 : SmoothTwo x d n S hS hAb anchor hn w pos hR t)
  (hu2 : SmoothTwo x d n S hS hAb anchor hn w pos hR u)
  (hsd : SelfDual x d n S hS hAb anchor hn w pos hR s)
  (htd : SelfDual x d n S hS hAb anchor hn w pos hR t)
  (hud : SelfDual x d n S hS hAb anchor hn w pos hR u)

private def selectedTargetSMul {M : Type*} [TopologicalSpace M]
    {A : NativeAtlasData M} {Y : A.Chart → Type*}
    [∀ i, NormedAddCommGroup (Y i)] [∀ i, InnerProductSpace ℝ (Y i)]
    {B : NativeAdjointData A Y} {R : NativeAlternatingTensorData A Y B 2}
    {H : NativeHodgeTwoData A Y} {R0 : NativeOrderedTensorData A Y B 0} :
    SMul ℝ (ActualNativeCores.Target A Y B R H R0) := inferInstance

private theorem selectedSmulExt {M : Type*} [TopologicalSpace M]
    {A : NativeAtlasData M} {Y : A.Chart → Type*}
    [∀ i, NormedAddCommGroup (Y i)] [∀ i, InnerProductSpace ℝ (Y i)]
    {B : NativeAdjointData A Y} {R : NativeAlternatingTensorData A Y B 2}
    {H : NativeHodgeTwoData A Y} {R0 : NativeOrderedTensorData A Y B 0}
    (a b : ActualNativeCores.Target A Y B R H R0) (c : ℝ)
    (p : a.1 = c • b.1) (q : a.2 = c • b.2) :
    a = c • b := Prod.ext p q

set_option maxHeartbeats 1800000 in
set_option synthInstance.maxHeartbeats 600000 in
p043_original_target_observe "core_smul_of_inferred_private"
private theorem p043OriginalCoreSmulProof (c : ℝ) (h0 : ∀i z,t.scalar i z=c•s.scalar i z)
    (h2 : ∀i z,t.two i z=c•s.two i z) :
    core x d n S hS hAb anchor hn w pos hR t ht0 ht2 htd =
      @HSMul.hSMul ℝ (TargetCore x d n S hS hAb anchor hn w pos hR)
        (TargetCore x d n S hS hAb anchor hn w pos hR)
        (@instHSMul ℝ (TargetCore x d n S hS hAb anchor hn w pos hR)
          (selectedTargetSMul (A := (p043_linear_original_Q% w).D7.native)
            (Y := F) (B := (P).D28.native) (R := (P).D29.tensor.alternating 2)
            (H := originalSelectedHodge x d n S hS hAb anchor hn (p043_linear_original_Q% w))
            (R0 := (P).D29.tensor.ordered 0))) c
        (core x d n S hS hAb anchor hn w pos hR s hs0 hs2 hsd) := by
  let hScalar := core_smul_scalar_component x d n S hS hAb anchor hn w pos hR
    s t hs0 ht0 hs2 ht2 hsd htd c h0
  let hTwo := core_smul_two_component x d n S hS hAb anchor hn w pos hR
    s t hs0 ht0 hs2 ht2 hsd htd c h2
  let a := core x d n S hS hAb anchor hn w pos hR t ht0 ht2 htd
  let b := core x d n S hS hAb anchor hn w pos hR s hs0 hs2 hsd
  p053_kernel_application (selectedSmulExt a b c) [hScalar,hTwo]

p043_original_target_observe "core_smul_of"
theorem core_smul_of :
    p043_original_scalar_whole_type% (@p043OriginalCoreSmulProof.{u}) :=
  @p043OriginalCoreSmulProof.{u}

p043_original_target_observe "core_smul_whole_original_guard"
run_cmd do
  let privateInfo ← Lean.getConstInfo ``p043OriginalCoreSmulProof
  let aliasInfo ← Lean.getConstInfo ``core_smul_of
  let aliasValue ← match aliasInfo with
    | .thmInfo info => pure info.value
    | _ => throwError "Original target core smul must remain an ordinary theorem"
  unless aliasInfo.type == privateInfo.type && aliasInfo.levelParams == privateInfo.levelParams do
    throwError "Original target core smul alias changed the full inferred type or universes"
  unless aliasValue.consumeMData == Lean.Expr.const privateInfo.name
      (privateInfo.levelParams.map Lean.Level.param) do
    throwError "Original target core smul alias is not the unapplied private proof constant"
  let expectedNames : Array String :=
    #["x", "d", "n", "S", "hS", "hAb", "anchor", "hn", "w", "pos", "hR",
      "s", "t", "hs0", "ht0", "hs2", "ht2", "hsd", "htd", "c", "h0", "h2"]
  let mut rest := aliasInfo.type
  let mut rows : Array Lean.Json := #[]
  for name in expectedNames do
    let .forallE actual type body bi := rest.consumeMData
      | throwError "Original target core smul has missing original binders"
    unless actual == Lean.Name.mkSimple name && bi == Lean.BinderInfo.default do
      throwError "Original target core smul changed the original binder name, order or kind"
    rows := rows.push (Lean.Json.mkObj [
      ("name", Lean.toJson actual.toString), ("binder_info", Lean.toJson (reprStr bi)),
      ("binder_type_hash", Lean.toJson (toString type.hash))])
    rest := body
  let result := rest.consumeMData
  unless result.getAppFn.isConstOf ``Eq && result.getAppArgs.size == 3 do
    throwError "Original target core smul result is not the complete equality"
  let originalCoreArgs? : Lean.Expr → Option (Array Lean.Expr) := fun termExpr => Id.run do
    let termExpr := termExpr.consumeMData
    if !termExpr.getAppFn.isConstOf ``core then return none
    let args := termExpr.getAppArgs
    if args.size != 15 then return none
    for idx in [:11] do
      if args[idx]!.consumeMData != Lean.Expr.bvar (21-idx) then return none
    return some ((args.extract 11 15).map Lean.Expr.consumeMData)
  unless originalCoreArgs? result.getAppArgs[1]! ==
      some #[Lean.Expr.bvar 9, Lean.Expr.bvar 7, Lean.Expr.bvar 5, Lean.Expr.bvar 3] do
    throwError "Original target core smul changed original t or its scalar/two/self-duality witnesses"
  let rhs := result.getAppArgs[2]!.consumeMData
  unless rhs.getAppFn.isConstOf ``HSMul.hSMul && rhs.getAppArgs.size == 6 &&
      rhs.getAppArgs[4]!.consumeMData == Lean.Expr.bvar 2 do
    throwError "Original target core smul lost the original right-hand scalar c"
  unless originalCoreArgs? rhs.getAppArgs[5]! ==
      some #[Lean.Expr.bvar 10, Lean.Expr.bvar 8, Lean.Expr.bvar 6, Lean.Expr.bvar 4] do
    throwError "Original target core smul changed original s or its scalar/two/self-duality witnesses"
  pure ()

#print axioms p043OriginalCoreSmulProof
#print axioms core_smul_of

#print axioms core_scalar_read
#print axioms core_two_read
#print axioms core_add_of
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationSelectedTarget

end
end P043N04OriginalTargetAssemblyPart5
