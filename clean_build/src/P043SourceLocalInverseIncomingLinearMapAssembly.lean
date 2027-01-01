import P043SourceLocalInverseCapsLinearPrefixAssembly
import P043SourceLocalInverseFullDataLinearityPrefixAssembly
import P043SourceLocalInverseCompactReadbacksPrefixAssembly
import P043SourceLocalInverseIncomingLinearPrefixAssembly
import P043SourceLocalInverseIncomingLinearityTail
import P043SourceLocalInverseIncomingScalarLinearityAssembly

set_option linter.unusedSectionVars false


section P043SourceLocalInverseAssemblyPart1
set_option maxErrors 1 -- P043_MINIMAL_INVERSE_INSTRUMENTATION

/-! Original incoming linear map, requiring both independently checked original linearity laws. -/
section SourceAssemblyPart10

/-! Literal linear map for the actual incoming gC inverse column. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 240000
set_option synthInstance.maxHeartbeats 300000
set_option maxRecDepth 8192
open Set Function
open scoped Topology ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationCompactToIncoming
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.Incoming809
  (incoming949Chart)
open Geometry.GG02 Geometry.GG02.Incoming809 Geometry.GG02.NormalizedFamily809 Geometry.GG26CanonicalFibre
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects ASDAdjoint ASDGeometry ASDCharacteristicNumbers
open KnotHolonomy.FullContracts20261013.ASDNormalConventions
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001 SourceActualIncomingUnknotCollar001
open P037SameWitness P037PairedNative P026FullFamilyGroupoid P026FullBundle P037OriginalFlat
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S) (anchor : Circle) (hn : 0<n)
  (w : Paired x d n S hn anchor) (pos : PositiveNormalConvention S)
  (hR : ReductionEndCondition S.bundle S.normalReduction)
  (D26 : GG26Data x d S hS hAb anchor)
attribute [local instance] KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationCompactToIncoming.instTopologicalSpaceActualTwoCapAttachmentCompletion_p043SourceLocalInverseIncomingLinearPrefixAssembly
local notation "D" => P026Original.ofOriginal x d n S hS hAb pos anchor hn w.Q hR
local notation "QF" => originalCoefficientFamily x d n S hn anchor w hS hAb pos hR
local notation "Core" => P043RotationSelectedCore.Core x d n S hS hAb anchor hn w.Q.D7 (D).D28 (D).D29
local notation "V" => InitialFibre x d S hS hAb anchor
local notation "F" => initialFrame S hS hAb anchor
local notation "g" => P043RotationPhysicalCutoff.gC x d n S hn anchor w.B
attribute [local instance] KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationCompactToIncoming.instNormedAddCommGroupInitialFibre_p043SourceLocalInverseIncomingLinearPrefixAssembly
attribute [local instance] KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationCompactToIncoming.instInnerProductSpaceRealInitialFibre_p043SourceLocalInverseIncomingLinearPrefixAssembly
variable (a : incomingCapBall)


attribute [local instance] KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationSelectedSource.instSMulRealSubtypeRawFamilyActualTwoCapAttachmentCompletionNativeNativeOrderedOfNatNatSelectedFibreMemSubmoduleCore_p043SourceInversePrefixAssembly01

/- These selectors use the existing original Submodule.module values.
No scalar operation, field, carrier, weight, or input is replaced. The public
full-context type and original-function checks below are outside their scope. -/
section IncomingOriginalSubmoduleSelectors
p043_full_data_linearity_observe "incoming_linear_original_source_module"
local instance p043IncomingOriginalSourceModule : Module ℝ Core :=
  Submodule.module Core

p043_full_data_linearity_observe "incoming_linear_original_target_module"
local instance p043IncomingOriginalTargetModule :
    Module ℝ (P043RotationIncomingCapSource.CapCore n x d S hS hAb anchor D26) :=
  Submodule.module (P043RotationIncomingCapSource.CapCore n x d S hS hAb anchor D26)

p043_full_data_linearity_observe "incoming_linear_004_linear"
def linear : Core→ₗ[ℝ]P043RotationIncomingCapSource.CapCore n x d S hS hAb anchor D26 := by
  run_tac Lean.Elab.Tactic.withMainContext do
    pure ()
    let goal ← Lean.Elab.Tactic.getMainGoal
    let goalType ← Lean.instantiateMVars (← goal.getType)
    if goalType.hasMVar || goalType.hasLevelMVar || goalType.hasLooseBVars then
      throwError "Incoming original constructor goal contains unresolved or loose variables"
    let .const mapName mapLevels := goalType.getAppFn.consumeMData
      | throwError "Incoming original constructor goal is not a literal LinearMap application"
    let mapArgs := goalType.getAppArgs
    unless mapName == ``LinearMap && mapArgs.size == 11 && mapLevels.length == 4 do
      throwError "Incoming original constructor changed the exact LinearMap arity or universes"
    unless mapArgs[0]!.consumeMData.isConstOf ``Real &&
        mapArgs[1]!.consumeMData.isConstOf ``Real &&
        mapArgs[4]!.consumeMData.getAppFn.isConstOf ``RingHom.id do
      throwError "Incoming original constructor changed the real identity scalar homomorphism"
    let lctx ← Lean.getLCtx
    let mut inventory : Array Lean.Json := #[]
    for decl in lctx do
      let type ← Lean.instantiateMVars decl.type
      let head := match type.getAppFn.consumeMData with
        | .const name _ => name.toString
        | _ => "NON_CONSTANT_HEAD"
      inventory := inventory.push (Lean.Json.mkObj [
        ("user_name_display_not_identity_proof", Lean.toJson decl.userName.toString),
        ("fvar_id_display_not_identity_proof", Lean.toJson decl.fvarId.name.toString),
        ("binder_info", Lean.toJson (reprStr decl.binderInfo)),
        ("type_head", Lean.toJson head), ("type_application_arity", Lean.toJson type.getAppArgs.size)])
    pure ()
    let expectedNames : Array String :=
      #["x", "d", "n", "", "S", "hS", "hAb", "anchor", "hn", "w", "pos", "hR", "D26", "a"]
    let mut originalArgs : Array Lean.Expr := #[]
    for idx in [:expectedNames.size] do
      let mut matchingLocals : Array Lean.Expr := #[]
      for decl in lctx do
        if idx == 3 then
          let type ← Lean.instantiateMVars decl.type
          if decl.binderInfo == Lean.BinderInfo.instImplicit &&
              type.getAppFn.isConstOf ``NeZero && type.getAppArgs.size == 3 &&
              type.getAppArgs.back! == originalArgs[2]! then
            matchingLocals := matchingLocals.push decl.toExpr
        else if decl.userName == Lean.Name.mkSimple expectedNames[idx]! &&
            decl.binderInfo == Lean.BinderInfo.default then
          matchingLocals := matchingLocals.push decl.toExpr
      unless matchingLocals.size == 1 do
        throwError ("Incoming original constructor requires a unique exact original local parameter at index " ++
          toString idx ++ ", observed=" ++ toString matchingLocals.size)
      originalArgs := originalArgs.push matchingLocals[0]!
    unless originalArgs.size == 14 do
      throwError "Incoming original constructor changed the fourteen original arguments"
    let .fvar setupId := originalArgs[4]!.consumeMData
      | throwError "Incoming original constructor setup is not the original local variable"
    let setupDecl ← setupId.getDecl
    let setupType ← Lean.instantiateMVars setupDecl.type
    let .const setupName setupLevels := setupType.getAppFn.consumeMData
      | throwError "Incoming original constructor setup is not the original Raw application"
    unless setupName == ``ASDSetup.Raw && setupLevels.length == 1 &&
        !setupType.hasLevelMVar do
      throwError "Incoming original constructor changed the original Raw universe"
    let coreInfo ← Lean.getConstInfo ``core
    let addInfo ← Lean.getConstInfo ``core_add
    let scalarInfo ← Lean.getConstInfo ``core_smul
    unless coreInfo.levelParams.length == 1 && addInfo.levelParams.length == 1 &&
        scalarInfo.levelParams.length == 1 do
      throwError "Incoming original constructor supplier universe arity changed"
    match coreInfo, addInfo, scalarInfo with
    | .defnInfo _, .thmInfo _, .thmInfo _ => pure ()
    | _, _, _ => throwError "Incoming original constructor requires the original function and two laws"
    let countForalls (expression : Lean.Expr) : Nat := Id.run do
      let mut cursor := expression.consumeMData
      let mut count := 0
      while cursor.isForall do
        count := count + 1
        cursor := cursor.bindingBody!.consumeMData
      return count
    unless countForalls coreInfo.type == 15 &&
        countForalls addInfo.type == 16 && countForalls scalarInfo.type == 16 do
      throwError "Incoming original constructor changed an original supplier telescope"
    let f ← Lean.Meta.withLocalDeclD (Lean.Name.mkSimple "s") mapArgs[5]! fun originalInput => do
      let applied := Lean.mkAppN (Lean.mkConst coreInfo.name setupLevels)
        ((originalArgs.extract 0 13) ++ #[originalInput, originalArgs[13]!])
      Lean.Meta.mkLambdaFVars #[originalInput] applied
    let hAdd := Lean.mkAppN (Lean.mkConst addInfo.name setupLevels) originalArgs
    let hSmul := Lean.mkAppN (Lean.mkConst scalarInfo.name setupLevels) originalArgs
    let .ctorInfo mapCtor ← Lean.getConstInfo ``LinearMap.mk
      | throwError "Original LinearMap constructor is not a stored constructor"
    let mapTypeInfo ← Lean.getConstInfo ``LinearMap
    unless mapCtor.induct == ``LinearMap && mapCtor.numParams == 11 && mapCtor.numFields == 2 &&
        mapCtor.levelParams == mapTypeInfo.levelParams do
      throwError "Original LinearMap constructor layout changed"
    let mut fieldTypes := mapCtor.type.instantiateLevelParams mapCtor.levelParams mapLevels
    for arg in mapArgs do
      let .forallE _ _ body _ := fieldTypes.consumeMData
        | throwError "Original LinearMap constructor lost a literal parameter"
      fieldTypes := body.instantiate1 arg
    let .forallE _ addHomType _ _ := fieldTypes.consumeMData
      | throwError "Original LinearMap constructor lost its AddHom field"
    let .const addHomName addHomLevels := addHomType.getAppFn.consumeMData
      | throwError "Original first LinearMap field is not an AddHom"
    let addHomArgs := addHomType.getAppArgs
    unless addHomName == ``AddHom && addHomArgs.size == 4 && addHomLevels.length == 2 &&
        addHomArgs[0]! == mapArgs[5]! && addHomArgs[1]! == mapArgs[6]! do
      throwError "Original AddHom field changed its exact source or target"
    let .ctorInfo addCtor ← Lean.getConstInfo ``AddHom.mk
      | throwError "Original AddHom constructor is not a stored constructor"
    let addTypeInfo ← Lean.getConstInfo ``AddHom
    unless addCtor.induct == ``AddHom && addCtor.numParams == 4 && addCtor.numFields == 2 &&
        addCtor.levelParams == addTypeInfo.levelParams do
      throwError "Original AddHom constructor layout changed"
    let addValue := Lean.mkAppN (Lean.mkConst addCtor.name addHomLevels)
      (addHomArgs ++ #[f, hAdd])
    let value := Lean.mkAppN (Lean.mkConst mapCtor.name mapLevels)
      (mapArgs ++ #[addValue, hSmul])
    if value.hasMVar || value.hasLevelMVar || value.hasLooseBVars then
      throwError "Original constructor term contains unresolved or loose variables"
    pure ()
    Lean.Elab.Tactic.closeMainGoal (Lean.Name.mkSimple "p043_incoming_original_linear_constructor") value
    pure ()

#print axioms linear

end IncomingOriginalSubmoduleSelectors

/- Full original fourteen-argument type outside the temporary original module selectors. -/
p043_full_data_linearity_observe "incoming_linear_original_full14_outside_selectors"
#check (@linear.{u} :
    ∀ (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]
      (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
      (hAb : EndpointIndexContracts.AbelianBoundary S) (anchor : Circle) (hn : 0<n)
      (w : Paired x d n S hn anchor) (pos : PositiveNormalConvention S)
      (hR : ReductionEndCondition S.bundle S.normalReduction)
      (D26 : GG26Data x d S hS hAb anchor) (a : incomingCapBall),
      P043RotationSelectedCore.Core x d n S hS hAb anchor hn w.Q.D7
        (P026Original.ofOriginal x d n S hS hAb pos anchor hn w.Q hR).D28
        (P026Original.ofOriginal x d n S hS hAb pos anchor hn w.Q hR).D29 →ₗ[ℝ]
      P043RotationIncomingCapSource.CapCore n x d S hS hAb anchor D26)

/- Read only the stored ordinary definition. Constructor and supplier layouts
are guards, not substitutes for checked assignment or the ordinary kernel. -/
p043_full_data_linearity_observe "incoming_linear_original_stored_constructor_guard"
run_cmd do
  let .defnInfo info ← Lean.getConstInfo ``linear
    | throwError "Incoming original linear map is not an ordinary definition"
  unless info.levelParams.length == 1 && !info.type.hasFVar &&
      !info.type.hasMVar && !info.type.hasLevelMVar && !info.type.hasLooseBVars &&
      !info.value.hasFVar && !info.value.hasMVar && !info.value.hasLevelMVar &&
      !info.value.hasLooseBVars do
    throwError "Incoming original linear map is not closed with its original universe"
  let expectedNames : Array String :=
    #["x", "d", "n", "", "S", "hS", "hAb", "anchor", "hn", "w", "pos", "hR", "D26", "a"]
  let mut type := info.type.consumeMData
  let mut value := info.value.consumeMData
  for index in [:14] do
    let .forallE name _ typeBody binder := type
      | throwError "Incoming original linear map lost an original type parameter"
    let .lam _ _ valueBody valueBinder := value
      | throwError "Incoming original linear map lost an original value parameter"
    let expectedBinder := if index == 3 then Lean.BinderInfo.instImplicit else Lean.BinderInfo.default
    unless binder == expectedBinder && valueBinder == expectedBinder &&
        (index == 3 || name.eraseMacroScopes.toString == expectedNames[index]!) do
      throwError "Incoming original linear map changed an original binder kind or order"
    type := typeBody.consumeMData
    value := valueBody.consumeMData
  unless type.isAppOfArity ``LinearMap 11 && !type.isForall &&
      value.isAppOfArity ``LinearMap.mk 13 do
    throwError "Incoming original linear map changed its exact full14/constructor layout"
  let mapArgs := value.getAppArgs
  let add := mapArgs[11]!.consumeMData
  unless add.isAppOfArity ``AddHom.mk 6 do
    throwError "Incoming original linear map changed the original additive constructor"
  let addArgs := add.getAppArgs
  let .lam _ _ functionBody .default := addArgs[4]!.consumeMData
    | throwError "Incoming original linear map changed the original function abstraction"
  unless functionBody.isAppOfArity ``core 15 do
    throwError "Incoming original linear map changed the actual original core function"
  let functionArgs := functionBody.getAppArgs
  for index in [:13] do
    unless functionArgs[index]! == Lean.Expr.bvar (14 - index) do
      throwError "Incoming original linear map changed an original context argument"
  unless functionArgs[13]! == Lean.Expr.bvar 0 && functionArgs[14]! == Lean.Expr.bvar 1 do
    throwError "Incoming original linear map changed the exact source input or incoming centre"
  for (lawName, law) in [( ``core_add, addArgs[5]!), (``core_smul, mapArgs[12]!)] do
    unless law.isAppOfArity lawName 14 do
      throwError "Incoming original linear map changed a whole original linearity law"
    let args := law.getAppArgs
    for index in [:14] do
      unless args[index]! == Lean.Expr.bvar (13 - index) do
        throwError "Incoming original linear map changed an original law argument"
  for selector in [``p043IncomingOriginalSourceModule, ``p043IncomingOriginalTargetModule] do
    let .defnInfo selectorInfo ← Lean.getConstInfo selector
      | throwError "Incoming original module selector is not an ordinary definition"
    let mut selectorBody := selectorInfo.value.consumeMData
    while selectorBody.isLambda do
      selectorBody := selectorBody.bindingBody!.consumeMData
    unless selectorBody.getAppFn.isConstOf ``Submodule.module do
      throwError "Incoming original module selector no longer reuses Submodule.module"
  pure ()

/- This theorem reads the actual original function outside the module-selector scope. -/
p043_full_data_linearity_observe "incoming_linear_original_function_outside_selectors"
private theorem p043IncomingOriginalLinearApply (s : Core) :
    linear x d n S hS hAb anchor hn w pos hR D26 a s =
      core x d n S hS hAb anchor hn w pos hR D26 s a := by
  rfl

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationCompactToIncoming

end
end SourceAssemblyPart10


end P043SourceLocalInverseAssemblyPart1
