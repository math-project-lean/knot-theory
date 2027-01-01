import P043N04OriginalTargetSmulAssembly
import P043N04OriginalTargetFieldProofAssembly

set_option linter.unusedSectionVars false
set_option maxErrors 1


/-! Preserved helper module: P043RotationCompactOriginalTargetLinear. -/
section P043N04OriginalTargetAssemblyPart7


/-! The actual original scalar plus genuine SD2 compact column is linear. -/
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
open Set Function
open scoped Topology ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationCompactOriginalTarget
open Geometry.GG02.NormalizedFamily809
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects ASDAdjoint ASDGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001
open ASDNormalConventions ASDCharacteristicNumbers
open KnotHolonomy.P002I02 KnotHolonomy.P036OriginalNativePhysicalCore
open KnotHolonomy.P036OriginalNativeHodgeData
open P037OriginalSourceSections P037PairedNative P037Hodge P037BandFields P037PairedSourceMetric
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S) (anchor : Circle) (hn : 0<n)
  (w : P037SameWitness.Paired x d n S hn anchor)
  (pos : PositiveNormalConvention S) (hR : ReductionEndCondition S.bundle S.normalReduction)
local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
local notation "QF" => originalCoefficientFamily x d n S hn anchor w hS hAb pos hR
local notation "f" => P043RotationPhysicalCutoff.fC x d n S hn anchor w.B
local notation "betaEq" => w.Q.betaEq.trans (w.beta_eq.trans w.B.same_beta.symm)
variable
  (R0 : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S)
    (originalNativeAdjoint S) 0)
  (Ra : NativeAlternatingTensorData (originalNativeAtlas S) (OriginalNativeColour S)
    (originalNativeAdjoint S) 2)
  (R2 : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S)
    (originalNativeAdjoint S) 2)


local notation "src" a => source x d n S hS hAb anchor hn w pos hR R0 Ra R2 a.1 a.2
local notation "fld" a => full x d n S hS hAb anchor hn w pos hR R0 Ra R2 a.1 a.2
local notation "out" a => core x d n S hS hAb anchor hn w pos hR R0 Ra R2 a.1 a.2
variable (a b : Input x d n S hS R0 Ra)

/-! Reuse the exact target operation of an already checked original supplier.
Only its eleven fixed geometry parameters are supplied here. The remaining
original telescope is inspected as raw bound variables, and no new dictionary
is synthesized or rebuilt. -/
namespace OriginalTargetOperationFromFixedGeometry
open Lean Meta Elab Term in
elab "p043_compact_original_target_dictionary% " supplied:term:max : term => do
  let supplier ← instantiateMVars (← elabTerm supplied none)
  if supplier.hasMVar || supplier.hasLooseBVars then
    throwError "Original target supplier has unresolved or loose variables"
  let supplier := supplier.consumeMData
  let suppliedArguments := supplier.getAppArgs
  let isAdd := supplier.getAppFn.isConstOf
    ``P043RotationSelectedTarget.core_add_of
  let isSmul := supplier.getAppFn.isConstOf
    ``P043RotationSelectedTarget.core_smul_of
  unless (isAdd || isSmul) && suppliedArguments.size == 11 do
    throwError "Target dictionary requires the original add/smul supplier at exactly its eleven geometry arguments"
  let supplierType ← instantiateMVars (← inferType supplier)
  if supplierType.hasMVar || supplierType.hasLooseBVars then
    throwError "Original target supplier type has unresolved or loose variables"
  let expectedNames : Array String := if isAdd then
    #["s", "t", "u", "hs0", "ht0", "hu0", "hs2", "ht2", "hu2", "hsd", "htd", "hud", "h0", "h2"]
  else
    #["s", "t", "hs0", "ht0", "hs2", "ht2", "hsd", "htd", "c", "h0", "h2"]
  let mut rest := supplierType
  for name in expectedNames do
    let .forallE actual _ body binderInfo := rest.consumeMData
      | throwError "Original target supplier lost a remaining original binder"
    unless actual == Name.mkSimple name && binderInfo == BinderInfo.default do
      throwError "Original target supplier changed remaining binder order, name or kind"
    rest := body
  let finalShape := rest.consumeMData
  unless finalShape.getAppFn.isConstOf ``Eq && finalShape.getAppArgs.size == 3 do
    throwError "Original target supplier must retain its complete equality after the original telescope"
  -- The remaining original binders stay as raw bound variables. Their validated
  -- telescope supplies the scope for these shape checks; no fresh local context
  -- is opened. The returned dictionary itself must have no loose bound variable.
  let equation := rest.consumeMData
  let equationArguments := equation.getAppArgs
  unless equation.getAppFn.isConstOf ``Eq && equationArguments.size == 3 do
    throwError "Original target supplier must conclude its original equality"
  let isOriginalCore (expression : Expr) (tailExpressions : Array Expr) : Bool := Id.run do
    let expression := expression.consumeMData
    let arguments := expression.getAppArgs
    if !expression.getAppFn.isConstOf ``P043RotationSelectedTarget.core || arguments.size != 15 then
      return false
    for index in [:11] do
      if arguments[index]!.consumeMData != suppliedArguments[index]!.consumeMData then
        return false
    return (arguments.extract 11 15).map Expr.consumeMData ==
      tailExpressions.map Expr.consumeMData
  let leftTail := if isAdd then
    #[Expr.bvar 11, Expr.bvar 8, Expr.bvar 5, Expr.bvar 2]
  else
    #[Expr.bvar 9, Expr.bvar 7, Expr.bvar 5, Expr.bvar 3]
  unless isOriginalCore equationArguments[1]! leftTail do
    throwError "Original target supplier changed its output source or original smoothness/self-duality witnesses"
  let operation := equationArguments[2]!.consumeMData
  let operationArguments := operation.getAppArgs
  unless operationArguments.size == 6 do
    throwError "Original target operation must retain its six arguments"
  if isAdd then
    unless operation.getAppFn.isConstOf ``HAdd.hAdd do
      throwError "Original target addition is not HAdd.hAdd"
    unless operationArguments[0]!.consumeMData == operationArguments[1]!.consumeMData &&
        operationArguments[1]!.consumeMData == operationArguments[2]!.consumeMData do
      throwError "Original target addition changed its homogeneous raw carriers"
    unless isOriginalCore operationArguments[4]!
        #[Expr.bvar 13, Expr.bvar 10, Expr.bvar 7, Expr.bvar 4] &&
        isOriginalCore operationArguments[5]!
        #[Expr.bvar 12, Expr.bvar 9, Expr.bvar 6, Expr.bvar 3] do
      throwError "Original target addition changed s/t or their original witnesses"
  else
    unless operation.getAppFn.isConstOf ``HSMul.hSMul do
      throwError "Original target scalar multiplication is not HSMul.hSMul"
    unless operationArguments[0]!.consumeMData.isConstOf ``Real &&
        operationArguments[1]!.consumeMData == operationArguments[2]!.consumeMData do
      throwError "Original target scalar multiplication changed Real or its homogeneous raw carriers"
    unless operationArguments[4]!.consumeMData == Expr.bvar 2 &&
        isOriginalCore operationArguments[5]!
        #[Expr.bvar 10, Expr.bvar 8, Expr.bvar 6, Expr.bvar 4] do
      throwError "Original target scalar multiplication changed c, s or the original witnesses"
  let carrier := operationArguments[1]!.consumeMData
  let carrierArguments := carrier.getAppArgs
  unless carrier.getAppFn.isConstOf ``P043RotationSelectedTarget.TargetCore &&
      carrierArguments.size == 11 do
    throwError "Original target operation lost its nominal eleven-argument TargetCore"
  for index in [:11] do
    unless carrierArguments[index]!.consumeMData == suppliedArguments[index]!.consumeMData do
      throwError "Original target carrier changed an original geometry parameter"
  -- Return the exact original RHS subtree, not a rebuilt product instance.
  let originalDictionary := operationArguments[3]!
  if originalDictionary.hasMVar || originalDictionary.hasLooseBVars then
    throwError "Original target dictionary contains unresolved or loose variables"
  let wrapper := originalDictionary.consumeMData
  let wrapperArguments := wrapper.getAppArgs
  if isAdd then
    unless wrapper.getAppFn.isConstOf ``instHAdd && wrapperArguments.size == 2 &&
        wrapperArguments[0]!.consumeMData == operationArguments[0]!.consumeMData do
      throwError "Original target addition changed its original instHAdd wrapper"
  else
    unless wrapper.getAppFn.isConstOf ``instHSMul && wrapperArguments.size == 3 &&
        wrapperArguments[0]!.consumeMData == operationArguments[0]!.consumeMData &&
        wrapperArguments[1]!.consumeMData == operationArguments[1]!.consumeMData do
      throwError "Original target scalar multiplication changed its original instHSMul wrapper"
  let dictionaryType ← instantiateMVars (← inferType originalDictionary)
  if dictionaryType.hasMVar || dictionaryType.hasLooseBVars then
    throwError "Original target dictionary type contains unresolved or loose variables"
  let dictionaryType := dictionaryType.consumeMData
  let dictionaryArguments := dictionaryType.getAppArgs
  unless dictionaryArguments.size == 3 do
    throwError "Original target dictionary class changed its arity"
  unless (isAdd && dictionaryType.getAppFn.isConstOf ``HAdd) ||
      (isSmul && dictionaryType.getAppFn.isConstOf ``HSMul) do
    throwError "Original target dictionary changed its HAdd/HSMul class"
  for index in [:3] do
    unless dictionaryArguments[index]!.consumeMData == operationArguments[index]!.consumeMData do
      throwError "Original target dictionary type changed a raw operation carrier"
  pure ()
  return originalDictionary
end OriginalTargetOperationFromFixedGeometry


p043_original_target_observe "compact_core_add"
theorem core_add : (out ((a+b : Input x d n S hS R0 Ra)))=
    (@HAdd.hAdd _ _ _
      (p043_compact_original_target_dictionary%
        (P043RotationSelectedTarget.core_add_of x d n S hS hAb anchor hn w pos hR))
      (out a) (out b)) :=
  P043RotationSelectedTarget.core_add_of x d n S hS hAb anchor hn w pos hR
    (fld a) (fld b) (fld (a+b))
    (scalar_smooth x d n S hS hAb anchor hn w pos hR R0 Ra R2 (a).1 (a).2)
    (scalar_smooth x d n S hS hAb anchor hn w pos hR R0 Ra R2 (b).1 (b).2)
    (scalar_smooth x d n S hS hAb anchor hn w pos hR R0 Ra R2 (a+b).1 (a+b).2)
    (two_smooth x d n S hS hAb anchor hn w pos hR R0 Ra R2 (a).1 (a).2)
    (two_smooth x d n S hS hAb anchor hn w pos hR R0 Ra R2 (b).1 (b).2)
    (two_smooth x d n S hS hAb anchor hn w pos hR R0 Ra R2 (a+b).1 (a+b).2)
    (two_selfDual x d n S hS hAb anchor hn w pos hR R0 Ra R2 (a).1 (a).2)
    (two_selfDual x d n S hS hAb anchor hn w pos hR R0 Ra R2 (b).1 (b).2)
    (two_selfDual x d n S hS hAb anchor hn w pos hR R0 Ra R2 (a+b).1 (a+b).2)
    (full_scalar_add x d n S hS hAb anchor hn w pos hR R0 Ra R2 a b)
    (full_two_add x d n S hS hAb anchor hn w pos hR R0 Ra R2 a b)

p043_original_target_observe "compact_core_smul"
theorem core_smul (c : ℝ) : (out ((c•a : Input x d n S hS R0 Ra)))=
    (letI originalTargetHSMul : HSMul ℝ
        (P043RotationSelectedTarget.TargetCore x d n S hS hAb anchor hn w pos hR)
        (P043RotationSelectedTarget.TargetCore x d n S hS hAb anchor hn w pos hR) :=
      p043_compact_original_target_dictionary%
        (P043RotationSelectedTarget.core_smul_of x d n S hS hAb anchor hn w pos hR)
     c•out a) :=
  P043RotationSelectedTarget.core_smul_of x d n S hS hAb anchor hn w pos hR
    (fld a) (fld (c•a))
    (scalar_smooth x d n S hS hAb anchor hn w pos hR R0 Ra R2 (a).1 (a).2)
    (scalar_smooth x d n S hS hAb anchor hn w pos hR R0 Ra R2 (c•a).1 (c•a).2)
    (two_smooth x d n S hS hAb anchor hn w pos hR R0 Ra R2 (a).1 (a).2)
    (two_smooth x d n S hS hAb anchor hn w pos hR R0 Ra R2 (c•a).1 (c•a).2)
    (two_selfDual x d n S hS hAb anchor hn w pos hR R0 Ra R2 (a).1 (a).2)
    (two_selfDual x d n S hS hAb anchor hn w pos hR R0 Ra R2 (c•a).1 (c•a).2)
    c (full_scalar_smul x d n S hS hAb anchor hn w pos hR R0 Ra R2 a c)
    (full_two_smul x d n S hS hAb anchor hn w pos hR R0 Ra R2 a c)

p043_original_target_observe "compact_original_core_api_shape"
run_cmd do
  let commonNames : Array String :=
    #["x", "d", "n", "S", "hS", "hAb", "anchor", "hn", "w", "pos", "hR", "R0", "Ra", "R2"]
  let entries : Array (Lean.Name × Lean.Name × Array String × Nat) :=
    #[( ``core_add, ``P043RotationSelectedTarget.core_add_of, #["a", "b"], 25),
      ( ``core_smul, ``P043RotationSelectedTarget.core_smul_of, #["a", "c"], 22)]
  let mut rows : Array Lean.Json := #[]
  for (publicName, supplierName, tailNames, argumentCount) in entries do
    let info ← Lean.getConstInfo publicName
    let value ← match info with
      | .thmInfo theoremInfo => pure theoremInfo.value
      | _ => throwError "Original compact core law must remain an ordinary theorem"
    unless info.levelParams.map Lean.Name.toString == ["u"] do
      throwError "Original compact core law changed its original universe parameter"
    let expectedNames := commonNames ++ tailNames
    let mut typeRest := info.type
    let mut valueRest := value
    for expectedName in expectedNames do
      let .forallE name _ body binderInfo := typeRest.consumeMData
        | throwError "Original compact core law is missing an original public argument"
      unless name == Lean.Name.mkSimple expectedName && binderInfo == Lean.BinderInfo.default do
        throwError "Original compact core law changed a public argument name, order or kind"
      let .lam _ _ valueBody valueBinderInfo := valueRest.consumeMData
        | throwError "Original compact core proof lost an original lambda argument"
      unless valueBinderInfo == Lean.BinderInfo.default do
        throwError "Original compact core proof changed an original lambda binder kind"
      typeRest := body
      valueRest := valueBody
    let equation := typeRest.consumeMData
    unless equation.getAppFn.isConstOf ``Eq && equation.getAppArgs.size == 3 do
      throwError "Original compact core law no longer states its complete equality"
    let supplierCall := valueRest.consumeMData
    let supplierArguments := supplierCall.getAppArgs
    unless supplierCall.getAppFn.isConstOf supplierName && supplierArguments.size == argumentCount do
      throwError "Original compact core law no longer uses its fully applied original whole supplier"
    for index in [:11] do
      unless supplierArguments[index]!.consumeMData == Lean.Expr.bvar (expectedNames.size - 1 - index) do
        throwError "Original compact core law changed a geometry argument of its original whole supplier"
    rows := rows.push (Lean.Json.mkObj [
      ("name", Lean.toJson publicName.toString),
      ("ordinary_theorem", Lean.toJson true),
      ("original_full_argument_count", Lean.toJson expectedNames.size),
      ("original_binder_names_order_kinds_and_universe", Lean.toJson true),
      ("actual_full_original_supplier", Lean.toJson supplierName.toString),
      ("actual_full_original_supplier_argument_count", Lean.toJson argumentCount),
      ("original_first11_geometry_arguments", Lean.toJson true),
      ("no_new_public_assumptions", Lean.toJson true)])
  pure ()


p043_original_target_observe "compact_linear"
def linear : Input x d n S hS R0 Ra→ₗ[ℝ]
    P043RotationSelectedTarget.TargetCore x d n S hS hAb anchor hn w pos hR where
  toFun a := out a
  map_add' := core_add x d n S hS hAb anchor hn w pos hR R0 Ra R2
  map_smul' c a := core_smul x d n S hS hAb anchor hn w pos hR R0 Ra R2 a c

#print axioms linear
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationCompactOriginalTarget

end
end P043N04OriginalTargetAssemblyPart7
