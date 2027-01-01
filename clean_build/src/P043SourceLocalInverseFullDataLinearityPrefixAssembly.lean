import P043RotationCompactFullData
import P043SourceInversePrefixAssembly01
import P043CompactFullDataReadback


namespace P043FullDataWholeConstantType
open Lean Meta Elab Term in
elab "p043_full_data_whole_type% " t:term:max : term => do
  let value ← elabTerm t none
  synthesizeSyntheticMVarsNoPostponing
  let value ← instantiateMVars value
  let .const _ _ := value.consumeMData
    | throwError "Whole full-data type header requires an unapplied constant"
  let type ← instantiateMVars (← inferType value)
  if value.hasMVar || type.hasMVar then
    throwError "Unresolved metavariables in whole full-data type header"
  return type
end P043FullDataWholeConstantType

section P043SourceLocalInverseAssemblyPart1
set_option maxErrors 1 -- P043_MINIMAL_INVERSE_INSTRUMENTATION

/-! Original helper P043RotationCompactFullDataLinearity; exact post-import bytes follow. -/
section SourceAssemblyPart8

/-! Shared literal readback and linearity of the selected compact
core's full normalized SOURCE, used by all three inverse columns. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 280000
set_option synthInstance.maxHeartbeats 300000
set_option maxRecDepth 8192
open Set Function
open scoped Topology ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationCompactToOriginal
open Geometry.GG02 Geometry.GG02.NormalizedFamily809
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects ASDAdjoint ASDGeometry ASDCharacteristicNumbers
open KnotHolonomy.FullContracts20261013.ASDNormalConventions
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001
open P037SameWitness P037PairedNative P026FullFamilyGroupoid P026FullBundle
open KnotHolonomy.P002I02 KnotHolonomy.P036OriginalNativePhysicalCore
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S) (anchor : Circle) (hn : 0<n)
  (w : Paired x d n S hn anchor) (pos : PositiveNormalConvention S)
  (hR : ReductionEndCondition S.bundle S.normalReduction)
local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
local notation "D" => P026Original.ofOriginal x d n S hS hAb pos anchor hn w.Q hR
local notation "QF" => originalCoefficientFamily x d n S hn anchor w hS hAb pos hR
local notation "Core" => P043RotationSelectedCore.Core x d n S hS hAb anchor hn w.Q.D7 (D).D28 (D).D29

/- Ordinary pointwise extensionality helpers. No geometric data or operation instance is changed. -/
private theorem p043FullDataCMMAddOfReads
    (F G H : ContinuousMultilinearMap ℝ (fun _ : Fin 1 => E4) AdjointModel)
    (h : ∀ v, H v = F v + G v) : H = F + G := by
  apply ContinuousMultilinearMap.ext
  intro v
  simpa only [ContinuousMultilinearMap.add_apply] using h v

private theorem p043FullDataCMMSmulOfReads
    (c : ℝ) (F G : ContinuousMultilinearMap ℝ (fun _ : Fin 1 => E4) AdjointModel)
    (h : ∀ v, G v = c • F v) : G = c • F := by
  apply ContinuousMultilinearMap.ext
  intro v
  simpa only [ContinuousMultilinearMap.smul_apply] using h v

section

p043_full_data_linearity_observe "fullData_add_whole_private"
private def p043FullDataWholeAddProof
    (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S) (anchor : Circle) (hn : 0<n)
  (w : Paired x d n S hn anchor) (pos : PositiveNormalConvention S)
  (hR : ReductionEndCondition S.bundle S.normalReduction)
    (s t : P043RotationSelectedCore.Core x d n S hS hAb anchor hn w.Q.D7 (P026Original.ofOriginal x d n S hS hAb pos anchor hn w.Q hR).D28 (P026Original.ofOriginal x d n S hS hAb pos anchor hn w.Q hR).D29) (i : Normalized809Index x d n S) (z : E4) :=
  show (_ : Prop) from
    p043FullDataCMMAddOfReads
      ((fullData x d n S hS hAb anchor hn w pos hR s).value i z)
      ((fullData x d n S hS hAb anchor hn w pos hR t).value i z)
      ((fullData x d n S hS hAb anchor hn w pos hR (s+t)).value i z) (by
        intro v
        have hFullRead := fullData_read x d n S hS hAb anchor hn w pos hR (s+t) i z v
        have hLeftRead := fullData_read x d n S hS hAb anchor hn w pos hR s i z v
        have hRightRead := fullData_read x d n S hS hAb anchor hn w pos hR t i z v
        have hNative := P043RotationSelectedSource.full_one_add
          x d n S hS hAb anchor hn w.Q.D7 (P026Original.ofOriginal x d n S hS hAb pos anchor hn w.Q hR).D28 (P026Original.ofOriginal x d n S hS hAb pos anchor hn w.Q hR).D29 s t i z
        have hEval := congrArg (fun T : E4→L[ℝ]AdjointModel => T (v 0)) hNative
        have hInputs := congrArg₂ (fun a b : AdjointModel => a+b) hLeftRead.symm hRightRead.symm
        exact hFullRead.trans (hEval.trans hInputs)
        )

p043_full_data_linearity_observe "fullData_add_whole_public"
theorem fullData_add :
    p043_full_data_whole_type% (@p043FullDataWholeAddProof.{u}) :=
  @p043FullDataWholeAddProof.{u}

p043_full_data_linearity_observe "fullData_add_whole_original_guard"
run_cmd do
  let privateInfo ← Lean.getConstInfo ``p043FullDataWholeAddProof
  let aliasInfo ← Lean.getConstInfo ``fullData_add
  let aliasValue ← match aliasInfo with
    | .thmInfo info => pure info.value
    | _ => throwError "Full-data public law must remain an ordinary theorem"
  unless aliasInfo.type == privateInfo.type && aliasInfo.levelParams == privateInfo.levelParams do
    throwError "Full-data law changed the complete private type or universes"
  unless aliasValue.consumeMData == Lean.Expr.const privateInfo.name
      (privateInfo.levelParams.map Lean.Level.param) do
    throwError "Full-data law value is not the unapplied private proof constant"
  let expectedNames : Array String := #["x", "d", "n", "", "S", "hS", "hAb", "anchor", "hn", "w", "pos", "hR", "s", "t", "i", "z"]
  let mut rest := aliasInfo.type
  let mut rows : Array Lean.Json := #[]
  for idx in [:expectedNames.size] do
    let .forallE actual type body bi := rest.consumeMData
      | throwError "Full-data law has missing original binders"
    if idx == 3 then
      unless bi == Lean.BinderInfo.instImplicit && type.getAppFn.isConstOf ``NeZero &&
          type.getAppArgs.size == 3 && type.getAppArgs.back! == Lean.Expr.bvar 0 do
        throwError "Full-data law changed its original NeZero n instance binder"
    else
      unless actual == Lean.Name.mkSimple expectedNames[idx]! && bi == Lean.BinderInfo.default do
        throwError "Full-data law changed original explicit binder name, order or kind"
    rows := rows.push (Lean.Json.mkObj [
      ("name", Lean.toJson actual.toString), ("binder_info", Lean.toJson (reprStr bi)),
      ("binder_type_hash", Lean.toJson (toString type.hash))])
    rest := body
  let result := rest.consumeMData
  unless result.getAppFn.isConstOf ``Eq && result.getAppArgs.size == 3 do
    throwError "Full-data law is not the complete original equality"
  let originalValueInput? : Lean.Expr → Option Lean.Expr := fun expression => Id.run do
    let value := expression.consumeMData
    unless value.getAppFn.isConstOf ``P043RotationFullOrderedSection.Data.value do return none
    let args := value.getAppArgs
    if args.size != 11 then return none
    let prefixIndices : Array Nat := #[15, 14, 13, 11, 7]
    for j in [:prefixIndices.size] do
      if args[j]!.consumeMData != Lean.Expr.bvar prefixIndices[j]! then return none
    let rank := args[7]!.consumeMData
    unless rank.getAppFn.isConstOf ``OfNat.ofNat && rank.getAppArgs.size == 3 &&
        rank.getAppArgs[1]!.consumeMData == Lean.Expr.lit (.natVal 1) do return none
    let coefficientFamily := args[6]!.consumeMData
    unless coefficientFamily.getAppFn.isConstOf ``originalCoefficientFamily do return none
    let familyArgs := coefficientFamily.getAppArgs
    let familyIndices : Array Nat := #[15, 14, 13, 11, 7, 8, 6, 10, 9, 5, 4]
    if familyArgs.size != familyIndices.size then return none
    for j in [:familyIndices.size] do
      if familyArgs[j]!.consumeMData != Lean.Expr.bvar familyIndices[j]! then return none
    if args[9]!.consumeMData != Lean.Expr.bvar 1 ||
        args[10]!.consumeMData != Lean.Expr.bvar 0 then return none
    let data := args[8]!.consumeMData
    unless data.getAppFn.isConstOf ``fullData do return none
    let dataArgs := data.getAppArgs
    let dataIndices : Array Nat := #[15, 14, 13, 11, 10, 9, 8, 7, 6, 5, 4]
    if dataArgs.size != 12 then return none
    for j in [:dataIndices.size] do
      if dataArgs[j]!.consumeMData != Lean.Expr.bvar dataIndices[j]! then return none
    return some dataArgs[11]!.consumeMData
  let lhs := result.getAppArgs[1]!.consumeMData
  let rhs := result.getAppArgs[2]!.consumeMData
  let some combinedInput := originalValueInput? lhs
    | throwError "Full-data law lost the original actual fullData/value left endpoint"
  unless combinedInput.getAppFn.isConstOf ``HAdd.hAdd && combinedInput.getAppArgs.size == 6 &&
      combinedInput.getAppArgs[4]!.consumeMData == Lean.Expr.bvar 3 &&
      combinedInput.getAppArgs[5]!.consumeMData == Lean.Expr.bvar 2 do
    throwError "Full-data add law changed the original ordered Core input s+t"
  unless rhs.getAppFn.isConstOf ``HAdd.hAdd && rhs.getAppArgs.size == 6 do
    throwError "Full-data add law lost the original right-hand CMM addition"
  unless originalValueInput? rhs.getAppArgs[4]! == some (Lean.Expr.bvar 3) &&
      originalValueInput? rhs.getAppArgs[5]! == some (Lean.Expr.bvar 2) do
    throwError "Full-data add law changed its original s/t value endpoints or order"
  pure ()

p043_full_data_linearity_observe "fullData_add_original_full_forall_readback"
#check (@fullData_add.{u} :
    ∀ (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]
      (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
      (hAb : EndpointIndexContracts.AbelianBoundary S) (anchor : Circle) (hn : 0<n)
      (w : Paired x d n S hn anchor) (pos : PositiveNormalConvention S)
      (hR : ReductionEndCondition S.bundle S.normalReduction)
      (s t : P043RotationSelectedCore.Core x d n S hS hAb anchor hn w.Q.D7
        (P026Original.ofOriginal x d n S hS hAb pos anchor hn w.Q hR).D28
        (P026Original.ofOriginal x d n S hS hAb pos anchor hn w.Q hR).D29)
      (i : Normalized809Index x d n S) (z : E4),
      (fullData x d n S hS hAb anchor hn w pos hR (s+t)).value i z=
        (fullData x d n S hS hAb anchor hn w pos hR s).value i z+
        (fullData x d n S hS hAb anchor hn w pos hR t).value i z)
#print axioms p043FullDataWholeAddProof

end

/- Reuse the exact original selected-Core scalar dictionary from the qualified original supplier. -/
attribute [local instance] KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationSelectedSource.instSMulRealSubtypeRawFamilyActualTwoCapAttachmentCompletionNativeNativeOrderedOfNatNatSelectedFibreMemSubmoduleCore_p043SourceInversePrefixAssembly01

section

p043_full_data_linearity_observe "fullData_smul_whole_private"
private def p043FullDataWholeSMulProof
    (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S) (anchor : Circle) (hn : 0<n)
  (w : Paired x d n S hn anchor) (pos : PositiveNormalConvention S)
  (hR : ReductionEndCondition S.bundle S.normalReduction)
    (c : ℝ) (s : P043RotationSelectedCore.Core x d n S hS hAb anchor hn w.Q.D7 (P026Original.ofOriginal x d n S hS hAb pos anchor hn w.Q hR).D28 (P026Original.ofOriginal x d n S hS hAb pos anchor hn w.Q hR).D29) (i : Normalized809Index x d n S) (z : E4) :=
  show (_ : Prop) from
    p043FullDataCMMSmulOfReads c
      ((fullData x d n S hS hAb anchor hn w pos hR s).value i z)
      ((fullData x d n S hS hAb anchor hn w pos hR (c•s)).value i z) (by
        intro v
        have hFullRead := fullData_read x d n S hS hAb anchor hn w pos hR (c•s) i z v
        have hRead := fullData_read x d n S hS hAb anchor hn w pos hR s i z v
        have hNative := P043RotationSelectedSource.full_one_smul
          x d n S hS hAb anchor hn w.Q.D7 (P026Original.ofOriginal x d n S hS hAb pos anchor hn w.Q hR).D28 (P026Original.ofOriginal x d n S hS hAb pos anchor hn w.Q hR).D29 c s i z
        have hEval := congrArg (fun T : E4→L[ℝ]AdjointModel => T (v 0)) hNative
        have hInput := congrArg (fun a : AdjointModel => c•a) hRead.symm
        exact hFullRead.trans (hEval.trans hInput)
        )

p043_full_data_linearity_observe "fullData_smul_whole_public"
theorem fullData_smul :
    p043_full_data_whole_type% (@p043FullDataWholeSMulProof.{u}) :=
  @p043FullDataWholeSMulProof.{u}

p043_full_data_linearity_observe "fullData_smul_whole_original_guard"
run_cmd do
  let privateInfo ← Lean.getConstInfo ``p043FullDataWholeSMulProof
  let aliasInfo ← Lean.getConstInfo ``fullData_smul
  let aliasValue ← match aliasInfo with
    | .thmInfo info => pure info.value
    | _ => throwError "Full-data public law must remain an ordinary theorem"
  unless aliasInfo.type == privateInfo.type && aliasInfo.levelParams == privateInfo.levelParams do
    throwError "Full-data law changed the complete private type or universes"
  unless aliasValue.consumeMData == Lean.Expr.const privateInfo.name
      (privateInfo.levelParams.map Lean.Level.param) do
    throwError "Full-data law value is not the unapplied private proof constant"
  let expectedNames : Array String := #["x", "d", "n", "", "S", "hS", "hAb", "anchor", "hn", "w", "pos", "hR", "c", "s", "i", "z"]
  let mut rest := aliasInfo.type
  let mut rows : Array Lean.Json := #[]
  for idx in [:expectedNames.size] do
    let .forallE actual type body bi := rest.consumeMData
      | throwError "Full-data law has missing original binders"
    if idx == 3 then
      unless bi == Lean.BinderInfo.instImplicit && type.getAppFn.isConstOf ``NeZero &&
          type.getAppArgs.size == 3 && type.getAppArgs.back! == Lean.Expr.bvar 0 do
        throwError "Full-data law changed its original NeZero n instance binder"
    else
      unless actual == Lean.Name.mkSimple expectedNames[idx]! && bi == Lean.BinderInfo.default do
        throwError "Full-data law changed original explicit binder name, order or kind"
    rows := rows.push (Lean.Json.mkObj [
      ("name", Lean.toJson actual.toString), ("binder_info", Lean.toJson (reprStr bi)),
      ("binder_type_hash", Lean.toJson (toString type.hash))])
    rest := body
  let result := rest.consumeMData
  unless result.getAppFn.isConstOf ``Eq && result.getAppArgs.size == 3 do
    throwError "Full-data law is not the complete original equality"
  let originalValueInput? : Lean.Expr → Option Lean.Expr := fun expression => Id.run do
    let value := expression.consumeMData
    unless value.getAppFn.isConstOf ``P043RotationFullOrderedSection.Data.value do return none
    let args := value.getAppArgs
    if args.size != 11 then return none
    let prefixIndices : Array Nat := #[15, 14, 13, 11, 7]
    for j in [:prefixIndices.size] do
      if args[j]!.consumeMData != Lean.Expr.bvar prefixIndices[j]! then return none
    let rank := args[7]!.consumeMData
    unless rank.getAppFn.isConstOf ``OfNat.ofNat && rank.getAppArgs.size == 3 &&
        rank.getAppArgs[1]!.consumeMData == Lean.Expr.lit (.natVal 1) do return none
    let coefficientFamily := args[6]!.consumeMData
    unless coefficientFamily.getAppFn.isConstOf ``originalCoefficientFamily do return none
    let familyArgs := coefficientFamily.getAppArgs
    let familyIndices : Array Nat := #[15, 14, 13, 11, 7, 8, 6, 10, 9, 5, 4]
    if familyArgs.size != familyIndices.size then return none
    for j in [:familyIndices.size] do
      if familyArgs[j]!.consumeMData != Lean.Expr.bvar familyIndices[j]! then return none
    if args[9]!.consumeMData != Lean.Expr.bvar 1 ||
        args[10]!.consumeMData != Lean.Expr.bvar 0 then return none
    let data := args[8]!.consumeMData
    unless data.getAppFn.isConstOf ``fullData do return none
    let dataArgs := data.getAppArgs
    let dataIndices : Array Nat := #[15, 14, 13, 11, 10, 9, 8, 7, 6, 5, 4]
    if dataArgs.size != 12 then return none
    for j in [:dataIndices.size] do
      if dataArgs[j]!.consumeMData != Lean.Expr.bvar dataIndices[j]! then return none
    return some dataArgs[11]!.consumeMData
  let lhs := result.getAppArgs[1]!.consumeMData
  let rhs := result.getAppArgs[2]!.consumeMData
  let some combinedInput := originalValueInput? lhs
    | throwError "Full-data law lost the original actual fullData/value left endpoint"
  unless combinedInput.getAppFn.isConstOf ``HSMul.hSMul && combinedInput.getAppArgs.size == 6 &&
      combinedInput.getAppArgs[4]!.consumeMData == Lean.Expr.bvar 3 &&
      combinedInput.getAppArgs[5]!.consumeMData == Lean.Expr.bvar 2 do
    throwError "Full-data scalar law changed the original Core input c•s"
  let scalarWrapper := combinedInput.getAppArgs[3]!.consumeMData
  unless scalarWrapper.getAppFn.isConstOf ``instHSMul && scalarWrapper.getAppArgs.size == 3 do
    throwError "Full-data scalar law changed its original scalar wrapper"
  let scalarDictionary := scalarWrapper.getAppArgs[2]!.consumeMData
  unless scalarDictionary.getAppFn.isConstOf
      ``P043RotationSelectedSource.instSMulRealSubtypeRawFamilyActualTwoCapAttachmentCompletionNativeNativeOrderedOfNatNatSelectedFibreMemSubmoduleCore_p043SourceInversePrefixAssembly01 &&
      scalarDictionary.getAppArgs.size == 11 do
    throwError "Full-data scalar law lost the exact original SelectedCore scalar dictionary"
  let dictionaryIndices : Array Nat := #[15, 14, 13, 11, 10, 9, 8, 7]
  for j in [:dictionaryIndices.size] do
    unless scalarDictionary.getAppArgs[j]!.consumeMData == Lean.Expr.bvar dictionaryIndices[j]! do
      throwError "Full-data scalar law changed the original scalar dictionary prefix arguments"
  unless rhs.getAppFn.isConstOf ``HSMul.hSMul && rhs.getAppArgs.size == 6 &&
      rhs.getAppArgs[4]!.consumeMData == Lean.Expr.bvar 3 &&
      originalValueInput? rhs.getAppArgs[5]! == some (Lean.Expr.bvar 2) do
    throwError "Full-data scalar law changed its original scalar or value endpoint"
  pure ()

p043_full_data_linearity_observe "fullData_smul_original_full_forall_readback"
#check (@fullData_smul.{u} :
    ∀ (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]
      (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
      (hAb : EndpointIndexContracts.AbelianBoundary S) (anchor : Circle) (hn : 0<n)
      (w : Paired x d n S hn anchor) (pos : PositiveNormalConvention S)
      (hR : ReductionEndCondition S.bundle S.normalReduction)
      (c : ℝ) (s : P043RotationSelectedCore.Core x d n S hS hAb anchor hn w.Q.D7
        (P026Original.ofOriginal x d n S hS hAb pos anchor hn w.Q hR).D28
        (P026Original.ofOriginal x d n S hS hAb pos anchor hn w.Q hR).D29)
      (i : Normalized809Index x d n S) (z : E4),
      (fullData x d n S hS hAb anchor hn w pos hR (c•s)).value i z=
        c•(fullData x d n S hS hAb anchor hn w pos hR s).value i z)
#print axioms p043FullDataWholeSMulProof

end

#print axioms fullData_add
#print axioms fullData_smul
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationCompactToOriginal

end
end SourceAssemblyPart8


end P043SourceLocalInverseAssemblyPart1
