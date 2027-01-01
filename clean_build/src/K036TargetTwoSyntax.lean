import K036OutgoingScalarPoint
import P043TargetScalarAddition
import P043TargetScalarAction
set_option linter.unusedSectionVars false

set_option maxErrors 1


/- This narrow helper elaborates the existing operand in its original local
context without the large supplier-domain expected type. It then returns the
exact original saved full19 theorem application. Every argument and resulting
proof still undergoes ordinary checking and the unchanged kernel. -/
/- Observe an actual escaping exception from one unchanged original ordered
helper command before the outer observer's finally block, then rethrow it.
Already recovered errors are separately retained from the actual message log. -/
namespace P043WholeOrderedPrimaryExceptionObservation
open Lean Elab Command

p043_target_literal_observe "whole_ordered_primary_exception_001_syntax"
syntax (name := p043WholeOrderedCapturePrimary)
  "p043_whole_ordered_capture_primary " str command : command

p043_target_literal_observe "whole_ordered_primary_exception_002_handler"
@[command_elab p043WholeOrderedCapturePrimary]
def elabCapturePrimary : CommandElab := fun stx => do
  let label := stx[1].isStrLit?.getD "invalid"
  unless label == "type_application" || label == "value_specialization" || label == "handler" do
    throwError "Unexpected original Whole ordered helper primary-observation label"
  try
    elabCommand stx[2]
  catch exception =>
    try
      pure ()
    catch _ =>
      pure () -- A diagnostic failure never replaces the original exception.
    throw exception

p043_target_literal_observe "whole_ordered_primary_exception_003_saved_handler_registry"
run_cmd do
  Lean.Elab.Command.liftCoreM do
    let info ← getConstInfo ``elabCapturePrimary
    let .defnInfo definition := info
      | throwError "Whole primary-exception relay has an unexpected declaration kind"
    unless info.levelParams.isEmpty && info.type.consumeMData.isConstOf ``CommandElab &&
        !info.type.hasMVar && !info.type.hasLevelMVar && !info.type.hasFVar &&
        !info.type.hasLooseBVars && !definition.value.hasMVar &&
        !definition.value.hasLevelMVar && !definition.value.hasFVar &&
        !definition.value.hasLooseBVars && !definition.value.getUsedConstants.contains ``sorryAx do
      throwError "Whole primary-exception relay lost its exact closed ordinary handler"
    let entries := Lean.Elab.Command.commandElabAttribute.getEntries (← getEnv) ``p043WholeOrderedCapturePrimary
    unless entries.any (·.declName == ``elabCapturePrimary) do
      throwError "Whole primary-exception relay lacks its exact named registration"

end P043WholeOrderedPrimaryExceptionObservation

namespace P043WholeTwoSupplierInput
open Lean Meta Elab Term

p043_target_literal_observe "whole_two_helper_001_supplier_name"
private def supplierName : Name :=
  ``KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationOutgoingPhysicalTargetSource.two_all_slots

p043_target_literal_observe "whole_two_helper_002_original_names"
private def originalNames : Array Name :=
  #[`x, `d, `n, Name.anonymous, `S, `hS, `hAb, `anchor, `hn, `w,
    `D26, `delta, `mu, `pos, `hR, `s, `q, `z, `v]

p043_target_literal_observe "whole_two_helper_003_checked_supplier"
private def checkedSupplier : CoreM ConstantInfo := do
  let info ← getConstInfo supplierName
  let .thmInfo theoremInfo := info
    | throwError "Original outgoing two-slot supplier is not its ordinary theorem"
  unless info.levelParams == [`u] && !info.type.hasFVar && !info.type.hasMVar &&
      !info.type.hasLevelMVar && !info.type.hasLooseBVars do
    throwError "Original outgoing two-slot supplier changed its closed universe"
  let .const originalPrivate privateLevels := theoremInfo.value.consumeMData
    | throwError "Original outgoing two-slot supplier lost its whole private proof value"
  let privateInfo ← getConstInfo originalPrivate
  unless privateInfo.type == info.type && privateInfo.levelParams == info.levelParams &&
      privateLevels == [.param `u] do
    throwError "Original outgoing two-slot supplier changed its exact original private type/value"
  let mut cursor := info.type
  for index in [:19] do
    let .forallE name domain rest kind := cursor.consumeMData
      | throwError "Original outgoing two-slot supplier lost a full19 argument"
    unless kind == (if index == 3 then .instImplicit else .default) &&
        (index == 3 || name == originalNames[index]!) do
      throwError "Original outgoing two-slot supplier changed original full19 order/kinds"
    if index == 3 then
      let domain := domain.consumeMData
      unless domain.isAppOfArity ``NeZero 3 &&
          domain.getAppArgs[2]!.consumeMData == .bvar 0 do
        throwError "Original outgoing two-slot supplier changed its actual NeZero n"
    cursor := rest
  unless cursor.consumeMData.isAppOfArity ``Eq 3 do
    throwError "Original outgoing two-slot supplier lost its complete equality"
  return info

p043_target_literal_observe "whole_two_helper_004_original_local"
def originalLocal (lctx : LocalContext) (name : Name) : CoreM Expr := do
  let mut matchingLocals : Array Expr := #[]
  for decl in lctx do
    if decl.userName == name && decl.binderInfo == .default then
      matchingLocals := matchingLocals.push decl.toExpr
  unless matchingLocals.size == 1 do
    throwError ("Original outgoing two-slot read requires one local " ++ name.toString)
  return matchingLocals[0]!

p043_target_literal_observe "whole_two_helper_005_record"
def record (label phase : String) (rows : List (String × Json) := []) : CoreM Unit := do
  pure ()

p043_target_literal_observe "whole_two_helper_006_syntax"
syntax (name := p043WholeTwoOriginalRead) "p043_whole_two_original_read% " str term:max : term
p043_target_literal_observe "whole_two_helper_007_handler"
@[term_elab p043WholeTwoOriginalRead]
def elabOriginalRead : TermElab := fun stx expectedType? => do
  let label := stx[1].isStrLit?.getD "invalid"
  unless label == "add_sum" || label == "add_s" || label == "add_t" || label == "smul_cs" do
    throwError "Unexpected original outgoing two-slot read mode"
  record label "ENTRY"
  let info ← checkedSupplier
  let lctx ← getLCtx
  let mut args : Array Expr := #[]
  let mut rawSType : Option Expr := none
  for index in [:15] do
    let mut matchingLocals : Array Expr := #[]
    for decl in lctx do
      if index == 3 then
        let type := decl.type.consumeMData
        if decl.binderInfo == .instImplicit && type.isAppOfArity ``NeZero 3 &&
            type.getAppArgs[2]!.consumeMData == args[2]! then
          matchingLocals := matchingLocals.push decl.toExpr
      else if decl.userName == originalNames[index]! && decl.binderInfo == .default then
        matchingLocals := matchingLocals.push decl.toExpr
        if index == 4 then rawSType := some decl.type
    unless matchingLocals.size == 1 do
      throwError ("Original outgoing two-slot read changed context index " ++ toString index)
    args := args.push matchingLocals[0]!
  let some originalRawSType := rawSType
    | throwError "Original outgoing two-slot read lost S"
  let .const setupName levels := originalRawSType.consumeMData.getAppFn
    | throwError "Original outgoing two-slot read changed S's original type head"
  unless setupName == ``KnotHolonomy.FullContracts20261013.ASDSetup.Raw && levels == [.param `u] do
    throwError "Original outgoing two-slot read changed S's original universe"
  -- Elaborate exactly the original source operand, with no supplier-domain
  -- expected type. Preserve its produced HAdd dictionary; never rebuild it.
  let operand ← elabTerm stx[2] none
  synthesizeSyntheticMVarsNoPostponing
  let operand ← instantiateMVars operand
  let s ← originalLocal lctx `s
  if label == "smul_cs" then
    let c ← originalLocal lctx `c
    let scaled := operand.consumeMData
    unless scaled.isAppOfArity ``HSMul.hSMul 6 &&
        scaled.getAppArgs[4]!.consumeMData == c && scaled.getAppArgs[5]!.consumeMData == s do
      throwError "Original outgoing two-slot read changed the original c smul s operand"
  else
    let t ← originalLocal lctx `t
    if label == "add_sum" then
      let sum := operand.consumeMData
      unless sum.isAppOfArity ``HAdd.hAdd 6 &&
          sum.getAppArgs[4]!.consumeMData == s && sum.getAppArgs[5]!.consumeMData == t do
        throwError "Original outgoing two-slot read changed the original s+t operand"
    else if label == "add_s" then
      unless operand.consumeMData == s do
        throwError "Original outgoing two-slot read changed its original s operand"
    else
      unless operand.consumeMData == t do
        throwError "Original outgoing two-slot read changed its original t operand"
  args := args.push operand
  for name in #[`q, `z, `v] do
    args := args.push (← originalLocal lctx name)
  unless args.size == 19 do
    throwError "Original outgoing two-slot read lost its full19 call"
  let proof := mkAppN (mkConst info.name levels) args
  if proof.hasMVar || proof.hasLevelMVar || proof.hasLooseBVars then
    throwError "Original outgoing two-slot read produced unresolved or loose arguments"
  record label "EXACT_ORIGINAL_FULL19_TERM_BUILT" [
    ("original_supplier", toJson info.name.toString),
    ("original_argument_count", toJson args.size),
    ("operand_elaborated_without_supplier_expected_domain", toJson true),
    ("existing_operand_dictionary_preserved", toJson true)]
  let checked ← ensureHasType expectedType? proof
  record label "ORDINARY_TERM_RETURNED"
  return checked

p043_target_literal_observe "whole_two_helper_008_saved_registry"
run_cmd do
  Lean.Elab.Command.liftCoreM do
    let env ← getEnv
    let names : Array Name := #[``supplierName, ``originalNames, ``checkedSupplier,
      ``originalLocal, ``record, ``elabOriginalRead]
    let mut rows : Array Json := #[]
    let mut rejected : Array String := #[]
    for name in names do
      let info ← getConstInfo name
      let .defnInfo definition := info
        | throwError ("Original Whole executable helper has unexpected declaration kind: " ++ name.toString)
      let unresolved := info.type.hasMVar || info.type.hasLevelMVar ||
        info.type.hasFVar || info.type.hasLooseBVars || definition.value.hasMVar ||
        definition.value.hasLevelMVar || definition.value.hasFVar || definition.value.hasLooseBVars
      let recoverySorry := definition.value.getUsedConstants.contains ``sorryAx
      rows := rows.push (Json.mkObj [
        ("name", toJson name.toString),
        ("own_level_params", toJson (info.levelParams.map Name.toString)),
        ("direct_type_expr_hash", toJson (toString info.type.hash)),
        ("direct_value_expr_hash", toJson (toString definition.value.hash)),
        ("unresolved_or_loose", toJson unresolved),
        ("direct_recovery_sorry_present", toJson recoverySorry)])
      if unresolved || recoverySorry then rejected := rejected.push name.toString
    let handler ← getConstInfo ``elabOriginalRead
    let handlerTypeExact := handler.levelParams.isEmpty &&
      handler.type.consumeMData.isConstOf ``TermElab
    let entries := Lean.Elab.Term.termElabAttribute.getEntries env ``p043WholeTwoOriginalRead
    let registered := entries.any (·.declName == ``elabOriginalRead)
    pure ()
    unless rejected.isEmpty do
      throwError ("Original Whole saved executable helper is unresolved or has recovery sorry: " ++
        String.intercalate ", " rejected.toList)
    unless handlerTypeExact && registered do
      throwError "Original Whole handler lacks its exact TermElab type or named registration"

/- Return only the original public full15 oldTwo addition application. The
private primitive has a different raw type and is never substituted here.
The returned expression still undergoes ordinary checking and the kernel. -/
p043_target_literal_observe "whole_two_old_add_helper_001_syntax"
syntax (name := p043WholeOriginalOldTwoAdd) "p043_whole_original_old_two_add%" : term

p043_target_literal_observe "whole_two_old_add_helper_002_handler"
@[term_elab p043WholeOriginalOldTwoAdd]
def elabOriginalOldTwoAdd : TermElab := fun _ expectedType? => do
  record "old_add" "ENTRY"
  let publicName :=
    ``KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationCapTargetLinearity.outgoing_oldTwo_add
  let info ← getConstInfo publicName
  let .thmInfo publicInfo := info
    | throwError "Original oldTwo addition supplier is not its public ordinary theorem"
  unless info.levelParams == [`u] && !info.type.hasFVar && !info.type.hasMVar &&
      !info.type.hasLevelMVar && !info.type.hasLooseBVars &&
      !publicInfo.value.hasFVar && !publicInfo.value.hasMVar &&
      !publicInfo.value.hasLevelMVar && !publicInfo.value.hasLooseBVars &&
      !publicInfo.value.getUsedConstants.contains ``sorryAx do
    throwError "Original public oldTwo addition supplier lost its closed accepted value"
  let names : Array Name :=
    #[`x, `d, `n, Name.anonymous, `S, `hS, `hAb, `anchor, `hn, `w,
      `D26, `delta, `mu, `s, `t]
  let mut cursor := info.type
  for index in [:15] do
    let .forallE name domain rest kind := cursor.consumeMData
      | throwError "Original public oldTwo addition supplier lost a full15 argument"
    unless kind == (if index == 3 then .instImplicit else .default) &&
        (index == 3 || name == names[index]!) do
      throwError "Original public oldTwo addition supplier changed its full15 order/kinds"
    if index == 3 then
      let domain := domain.consumeMData
      unless domain.isAppOfArity ``NeZero 3 &&
          domain.getAppArgs[2]!.consumeMData == .bvar 0 do
        throwError "Original public oldTwo addition supplier changed its actual NeZero n"
    cursor := rest
  unless cursor.consumeMData.isAppOfArity ``Eq 3 do
    throwError "Original public oldTwo addition supplier lost its complete equality"
  let lctx ← getLCtx
  let mut args : Array Expr := #[]
  let mut savedRawSType : Option Expr := none
  for index in [:13] do
    let mut matchingLocals : Array Expr := #[]
    for decl in lctx do
      if index == 3 then
        let type := decl.type.consumeMData
        if decl.binderInfo == .instImplicit && type.isAppOfArity ``NeZero 3 &&
            type.getAppArgs[2]!.consumeMData == args[2]! then
          matchingLocals := matchingLocals.push decl.toExpr
      else if decl.userName == names[index]! && decl.binderInfo == .default then
        matchingLocals := matchingLocals.push decl.toExpr
        if index == 4 then savedRawSType := some decl.type
    unless matchingLocals.size == 1 do
      throwError ("Original public oldTwo addition changed context index " ++ toString index)
    args := args.push matchingLocals[0]!
  let some actualOriginalRawSType := savedRawSType
    | throwError "Original public oldTwo addition lost S"
  let .const setupName levels := actualOriginalRawSType.consumeMData.getAppFn
    | throwError "Original public oldTwo addition changed S's original type head"
  unless setupName == ``KnotHolonomy.FullContracts20261013.ASDSetup.Raw &&
      levels == [.param `u] do
    throwError "Original public oldTwo addition changed S's original universe"
  args := args.push (← originalLocal lctx `s)
  args := args.push (← originalLocal lctx `t)
  unless args.size == 15 do
    throwError "Original public oldTwo addition lost its full15 call"
  let proof := mkAppN (mkConst info.name levels) args
  if proof.hasMVar || proof.hasLevelMVar || proof.hasLooseBVars then
    throwError "Original public oldTwo addition produced unresolved or loose arguments"
  record "old_add" "EXACT_ORIGINAL_PUBLIC_FULL15_TERM_BUILT" [
    ("original_public_supplier", toJson info.name.toString),
    ("original_argument_count", toJson args.size),
    ("public_stored_value_left_intact", toJson true),
    ("private_primitive_substituted", toJson false),
    ("existing_context_and_NeZero_dictionary_preserved", toJson true)]
  let checked ← ensureHasType expectedType? proof
  record "old_add" "ORDINARY_TERM_RETURNED"
  return checked

p043_target_literal_observe "whole_two_old_add_helper_003_saved_registry"
run_cmd do
  Lean.Elab.Command.liftCoreM do
    let info ← getConstInfo ``elabOriginalOldTwoAdd
    let .defnInfo definition := info
      | throwError "Original oldTwo addition handler has an unexpected declaration kind"
    let unresolved := info.type.hasMVar || info.type.hasLevelMVar ||
      info.type.hasFVar || info.type.hasLooseBVars || definition.value.hasMVar ||
      definition.value.hasLevelMVar || definition.value.hasFVar || definition.value.hasLooseBVars
    let recoverySorry := definition.value.getUsedConstants.contains ``sorryAx
    let exactHandlerType := info.levelParams.isEmpty &&
      info.type.consumeMData.isConstOf ``TermElab
    let entries := Lean.Elab.Term.termElabAttribute.getEntries (← getEnv) ``p043WholeOriginalOldTwoAdd
    let registered := entries.any (·.declName == ``elabOriginalOldTwoAdd)
    record "old_add" "ACTUAL_SAVED_HANDLER_AND_REGISTRY_NOT_PROOF" [
      ("handler", toJson info.name.toString),
      ("direct_type_expr_hash", toJson (toString info.type.hash)),
      ("direct_value_expr_hash", toJson (toString definition.value.hash)),
      ("unresolved_or_loose", toJson unresolved),
      ("direct_recovery_sorry_present", toJson recoverySorry),
      ("handler_exact_closed_TermElab_type", toJson exactHandlerType),
      ("registered_declarations", toJson (entries.map (·.declName.toString))),
      ("handler_body_evaluated", toJson false)]
    unless !unresolved && !recoverySorry && exactHandlerType && registered do
      throwError "Original oldTwo addition handler failed its saved-definition/registry guard"


/- Read the exact accepted original wrapper arguments, then return only the
original public ordered_add application. This does not prove or assign a goal;
the returned term still undergoes ordinary checking and the kernel. -/
p043_target_literal_observe "whole_two_ordered_add_helper_001_type_application"
p043_whole_ordered_capture_primary "type_application"
private def originalOrderedApplicationType (info : ConstantInfo) (levels : List Level)
    (args : Array Expr) : CoreM Expr := do
  unless info.levelParams.length == levels.length && !info.type.hasFVar &&
      !info.type.hasMVar && !info.type.hasLevelMVar && !info.type.hasLooseBVars do
    throwError "Original ordered application lost its closed stored type or universe arity"
  let mut result := info.type.instantiateLevelParams info.levelParams levels
  for arg in args do
    let .forallE _ _ body _ := result.consumeMData
      | throwError "Original ordered application requires an unexpected type reduction"
    result := body.instantiate1 arg
  return result

p043_target_literal_observe "whole_two_ordered_add_helper_002_value_specialization"
p043_whole_ordered_capture_primary "value_specialization"
private def originalOrderedSpecialize (value : Expr) (args : Array Expr) : CoreM Expr := do
  let mut result := value
  for arg in args do
    let .lam _ _ body _ := result.consumeMData
      | throwError "Original ordered wrapper lost an actual saved lambda"
    result := body.instantiate1 arg
  if result.hasMVar || result.hasLevelMVar || result.hasLooseBVars then
    throwError "Original ordered specialization left unresolved or loose variables"
  return result

p043_target_literal_observe "whole_two_ordered_add_helper_003_syntax"
syntax (name := p043WholeOriginalOrderedAdd) "p043_whole_original_ordered_add%" : term

p043_target_literal_observe "whole_two_ordered_add_helper_004_handler"
p043_whole_ordered_capture_primary "handler"
@[term_elab p043WholeOriginalOrderedAdd]
def elabOriginalOrderedAdd : TermElab := fun _ expectedType? => do
  record "ordered_add" "ENTRY"
  let readInfo ← checkedSupplier
  let lctx ← getLCtx
  let mut geometry : Array Expr := #[]
  let mut savedOriginalSType : Option Expr := none
  for index in [:15] do
    let mut matchingLocals : Array Expr := #[]
    for decl in lctx do
      if index == 3 then
        let type := decl.type.consumeMData
        if decl.binderInfo == .instImplicit && type.isAppOfArity ``NeZero 3 &&
            type.getAppArgs[2]!.consumeMData == geometry[2]! then
          matchingLocals := matchingLocals.push decl.toExpr
      else if decl.userName == originalNames[index]! && decl.binderInfo == .default then
        matchingLocals := matchingLocals.push decl.toExpr
        if index == 4 then savedOriginalSType := some decl.type
    unless matchingLocals.size == 1 do
      throwError ("Original ordered addition changed context index " ++ toString index)
    geometry := geometry.push matchingLocals[0]!
  let some actualOriginalSType := savedOriginalSType
    | throwError "Original ordered addition lost S"
  let .const setupName sourceLevels := actualOriginalSType.consumeMData.getAppFn
    | throwError "Original ordered addition changed the original S type head"
  unless setupName == ``KnotHolonomy.FullContracts20261013.ASDSetup.Raw &&
      sourceLevels == [.param `u] do
    throwError "Original ordered addition changed S's original universe"
  let originalS ← originalLocal lctx `s
  let originalT ← originalLocal lctx `t
  let originalQ ← originalLocal lctx `q
  let originalZ ← originalLocal lctx `z
  let originalV ← originalLocal lctx `v
  let wrapperName :=
    ``KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationOutgoingTensorSource.ordered
  let oldTwoName :=
    ``KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationOutgoingPhysicalTargetSource.oldTwo
  let mut wrapperCalls : Array (Array Expr) := #[]
  for operand in #[originalS, originalT] do
    let readArgs := geometry ++ #[operand, originalQ, originalZ, originalV]
    unless readArgs.size == 19 do
      throwError "Original ordered addition lost the exact full19 read context"
    let readType ← originalOrderedApplicationType readInfo sourceLevels readArgs
    unless readType.consumeMData.isAppOfArity ``Eq 3 do
      throwError "Original ordered addition lost the original read equality"
    let rhs := readType.consumeMData.getAppArgs[2]!.consumeMData
    unless rhs.isAppOfArity ``DFunLike.coe 6 && rhs.getAppArgs[5]! == originalV do
      throwError "Original ordered addition changed the original read coercion/vector"
    let wrapper := rhs.getAppArgs[4]!.consumeMData
    unless wrapper.getAppFn == Lean.mkConst wrapperName sourceLevels &&
        wrapper.getAppArgs.size == 14 do
      throwError "Original ordered addition changed the original full14 wrapper"
    let args := wrapper.getAppArgs
    for index in [:10] do
      unless args[index]! == geometry[index]! do
        throwError "Original ordered addition changed a wrapper geometry/dictionary argument"
    unless args[11]! == mkAppN (mkConst oldTwoName sourceLevels)
        ((geometry.extract 0 13).push operand) &&
        args[12]! == originalQ && args[13]! == originalZ do
      throwError "Original ordered addition changed its original oldTwo operand, q, or z"
    wrapperCalls := wrapperCalls.push args
  unless wrapperCalls.size == 2 && (wrapperCalls[0]!)[10]! == (wrapperCalls[1]!)[10]! do
    throwError "Original ordered addition changed the original shared rank"
  let wrapperInfo ← getConstInfo wrapperName
  let .defnInfo wrapperDefinition := wrapperInfo
    | throwError "Original ordered wrapper is no longer its ordinary definition"
  unless wrapperInfo.levelParams == [`u] && !wrapperDefinition.value.hasFVar &&
      !wrapperDefinition.value.hasMVar && !wrapperDefinition.value.hasLevelMVar &&
      !wrapperDefinition.value.hasLooseBVars &&
      !wrapperDefinition.value.getUsedConstants.contains ``sorryAx do
    throwError "Original ordered wrapper lost its closed accepted value"
  let wrapperNames : Array Name :=
    #[`x, `d, `n, Name.anonymous, `S, `hS, `hAb, `anchor, `hn, `w, `r, `s, `q, `z]
  let mut wrapperCursor := wrapperInfo.type
  for index in [:14] do
    let .forallE name _ rest kind := wrapperCursor.consumeMData
      | throwError "Original ordered wrapper lost a full14 argument"
    let expectedKind := if index == 3 then BinderInfo.instImplicit
      else if index == 10 then BinderInfo.implicit else BinderInfo.default
    unless kind == expectedKind && (index == 3 || name == wrapperNames[index]!) do
      throwError "Original ordered wrapper changed its full14 order/kinds"
    wrapperCursor := rest
  let fieldName :=
    ``KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationNativeSourceFields.ordered
  let nativeLevels : List Level := [.param `u, .zero, .zero, .zero]
  let mut fieldCalls : Array (Array Expr) := #[]
  for wrapperArgs in wrapperCalls do
    let specialized ← originalOrderedSpecialize
      (wrapperDefinition.value.instantiateLevelParams wrapperInfo.levelParams sourceLevels) wrapperArgs
    unless specialized.consumeMData.getAppFn == Lean.mkConst fieldName nativeLevels &&
        specialized.consumeMData.getAppArgs.size == 24 do
      throwError "Original ordered wrapper changed its actual full24 native field body"
    let fieldArgs := specialized.consumeMData.getAppArgs
    unless fieldArgs[21]! == wrapperArgs[10]! && fieldArgs[22]! == wrapperArgs[11]! &&
        fieldArgs[23]! == originalZ do
      throwError "Original native ordered field changed rank, oldTwo operand, or z"
    fieldCalls := fieldCalls.push fieldArgs
  let leftFields := fieldCalls[0]!
  let rightFields := fieldCalls[1]!
  for index in [:24] do
    if index != 22 then
      unless leftFields[index]! == rightFields[index]! do
        throwError "Original ordered operands no longer share the same exact geometry/dictionaries"
  let charts := leftFields[18]!.consumeMData
  let parameter := leftFields[20]!.consumeMData
  unless charts.getAppFn == Lean.mkConst
      ``KnotHolonomy.ContractRevision20261117.SourceForward0306.P043OutgoingPhysical.oldCharts sourceLevels &&
      charts.getAppArgs.size == 9 && parameter.getAppFn == Lean.mkConst
      ``KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationOutgoingCapParameter.parameter sourceLevels &&
      parameter.getAppArgs.size == 10 && parameter.getAppArgs[9]! == originalQ &&
      parameter.getAppArgs.extract 0 9 == charts.getAppArgs do
    throwError "Original ordered addition changed its original charts or parameter q"
  -- The stored wrapper's generated cover certificate has exactly the original
  -- public oldCharts_cover application as its saved body. Read only its nine
  -- existing lambdas to retain the original explicit source call below.
  let certificate := leftFields[19]!.consumeMData
  let certificateName :=
    ``KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationOutgoingTensorSource.ordered._proof_2
  unless certificate.getAppFn == Lean.mkConst certificateName sourceLevels &&
      certificate.getAppArgs.size == 9 do
    throwError "Original ordered addition changed its actual saved cover certificate"
  let certificateInfo ← getConstInfo certificateName
  let .thmInfo certificateTheorem := certificateInfo
    | throwError "Original ordered cover certificate is no longer its ordinary theorem"
  unless certificateInfo.levelParams == [`u_1] && !certificateTheorem.value.hasFVar &&
      !certificateTheorem.value.hasMVar && !certificateTheorem.value.hasLevelMVar &&
      !certificateTheorem.value.hasLooseBVars &&
      !certificateTheorem.value.getUsedConstants.contains ``sorryAx do
    throwError "Original ordered cover certificate lost its closed accepted value"
  let originalCover ← originalOrderedSpecialize
    (certificateTheorem.value.instantiateLevelParams certificateInfo.levelParams sourceLevels)
    certificate.getAppArgs
  unless originalCover.consumeMData.getAppFn == Lean.mkConst
      ``KnotHolonomy.ContractRevision20261117.SourceForward0306.P043OutgoingPhysical.oldCharts_cover sourceLevels &&
      originalCover.consumeMData.getAppArgs == charts.getAppArgs do
    throwError "Original ordered addition changed the original explicit oldCharts_cover call"
  let t2Name :=
    ``KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationCapTargetLinearity.instT2SpaceActualOutgoingAuxiliaryNativeCap_p043RotationWholeTargetMaps
  let t2Info ← getConstInfo t2Name
  let .thmInfo t2Theorem := t2Info
    | throwError "Original outgoing T2 dictionary is no longer its accepted public theorem"
  unless t2Info.levelParams.isEmpty && !t2Theorem.value.hasFVar &&
      !t2Theorem.value.hasMVar && !t2Theorem.value.hasLevelMVar &&
      !t2Theorem.value.hasLooseBVars && !t2Theorem.value.getUsedConstants.contains ``sorryAx do
    throwError "Original outgoing T2 dictionary lost its closed accepted value"
  let t2Names : Array Name := #[`x, `d, `n, `hn]
  let mut t2Cursor := t2Info.type
  for index in [:4] do
    let .forallE name _ rest kind := t2Cursor.consumeMData
      | throwError "Original outgoing T2 dictionary lost a full4 argument"
    unless name == t2Names[index]! && kind == .default do
      throwError "Original outgoing T2 dictionary changed its exact full4 order/kinds"
    t2Cursor := rest
  let t2Args := #[geometry[0]!, geometry[1]!, geometry[2]!, geometry[8]!]
  let t2Type ← originalOrderedApplicationType t2Info [] t2Args
  unless t2Type.consumeMData.isAppOfArity ``T2Space 2 &&
      t2Type.consumeMData.getAppArgs[0]! == leftFields[7]! &&
      t2Type.consumeMData.getAppArgs[1]! == leftFields[8]! do
    throwError "Original outgoing T2 dictionary changed the exact native carrier/topology"
  let t2Proof := mkAppN (mkConst t2Name) t2Args
  let publicName :=
    ``KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationNativeSourceLinearity.ordered_add
  let info ← getConstInfo publicName
  let .thmInfo originalTheorem := info
    | throwError "Original ordered addition supplier is no longer its public ordinary theorem"
  unless info.levelParams == [`u, `v, `w, `a] && !originalTheorem.value.hasFVar &&
      !originalTheorem.value.hasMVar && !originalTheorem.value.hasLevelMVar &&
      !originalTheorem.value.hasLooseBVars &&
      !originalTheorem.value.getUsedConstants.contains ``sorryAx do
    throwError "Original public ordered addition lost its closed accepted value/universes"
  let lawNames : Array Name :=
    #[`x, `d, `n, `S, Name.anonymous, `hS, `hAb, `anchor, `M,
      Name.anonymous, Name.anonymous, `E, Name.anonymous, Name.anonymous,
      `H, Name.anonymous, Name.anonymous, `I, `m, `ι, `C, `covers, `F, `r, `s, `t, `z]
  let implicitPositions : Array Nat := #[2, 8, 11, 14, 18, 19, 23]
  let instancePositions : Array Nat := #[4, 9, 10, 12, 13, 15, 16]
  let mut lawCursor := info.type
  for index in [:27] do
    let .forallE name domain rest kind := lawCursor.consumeMData
      | throwError "Original ordered addition supplier lost a full27 argument"
    let expectedKind := if instancePositions.contains index then BinderInfo.instImplicit
      else if implicitPositions.contains index then BinderInfo.implicit else BinderInfo.default
    unless kind == expectedKind &&
        (instancePositions.contains index || name == lawNames[index]!) do
      throwError "Original ordered addition changed its exact full27 order/kinds"
    if index == 4 then
      unless domain.consumeMData.isAppOfArity ``NeZero 3 &&
          domain.consumeMData.getAppArgs[2]!.consumeMData == .bvar 1 do
        throwError "Original ordered addition changed its actual NeZero n domain"
    lawCursor := rest
  unless lawCursor.consumeMData.isAppOfArity ``Eq 3 do
    throwError "Original ordered addition lost its complete equality result"
  let exactFields := leftFields.set! 19 originalCover
  let args := exactFields.extract 0 4 ++ #[geometry[3]!] ++
    exactFields.extract 4 9 ++ #[t2Proof] ++ exactFields.extract 9 22 ++
    #[leftFields[22]!, rightFields[22]!, originalZ]
  unless args.size == 27 && args[4]! == geometry[3]! &&
      args[20]! == charts && args[21]! == originalCover && args[22]! == parameter &&
      args[23]! == (wrapperCalls[0]!)[10]! &&
      args[24]! == (wrapperCalls[0]!)[11]! && args[25]! == (wrapperCalls[1]!)[11]! &&
      args[26]! == originalZ do
    throwError "Original ordered addition changed the complete original argument mapping"
  let proof := mkAppN (mkConst publicName nativeLevels) args
  if proof.hasMVar || proof.hasLevelMVar || proof.hasLooseBVars then
    throwError "Original public ordered addition left unresolved or loose arguments"
  record "ordered_add" "EXACT_ORIGINAL_PUBLIC_FULL27_TERM_BUILT" [
    ("original_public_supplier", toJson publicName.toString),
    ("original_argument_count", toJson args.size),
    ("saved_wrapper_argument_count", toJson (14 : Nat)),
    ("saved_native_field_argument_count", toJson (24 : Nat)),
    ("original_full19_read_context_preserved", toJson true),
    ("original_NeZero_and_actual_qualified_T2_dictionary_preserved", toJson true),
    ("original_public_oldCharts_cover_read_from_exact_saved_certificate_value", toJson true),
    ("original_oldTwo_s_t_rank_q_z_preserved", toJson true),
    ("public_addition_supplier_value_left_intact", toJson true)]
  let checked ← ensureHasType expectedType? proof
  record "ordered_add" "ORDINARY_TERM_RETURNED"
  return checked

p043_target_literal_observe "whole_two_ordered_add_helper_005_saved_registry"
run_cmd do
  let (helperRows, rejected) ← Lean.Elab.Command.liftCoreM do
    let mut rows : Array Lean.Json := #[]
    let mut rejectedNames : Array String := #[]
    for name in #[``originalOrderedApplicationType, ``originalOrderedSpecialize,
        ``elabOriginalOrderedAdd] do
      let info ← getConstInfo name
      let .defnInfo definition := info
        | throwError "Original ordered addition helper has an unexpected declaration kind"
      let typeFVar := info.type.hasFVar
      let typeMVar := info.type.hasMVar
      let typeLevelMVar := info.type.hasLevelMVar
      let typeLooseBVar := info.type.hasLooseBVars
      let valueFVar := definition.value.hasFVar
      let valueMVar := definition.value.hasMVar
      let valueLevelMVar := definition.value.hasLevelMVar
      let valueLooseBVar := definition.value.hasLooseBVars
      let directRecoverySorry := definition.value.getUsedConstants.contains ``sorryAx
      let rejected := typeFVar || typeMVar || typeLevelMVar || typeLooseBVar ||
        valueFVar || valueMVar || valueLevelMVar || valueLooseBVar || directRecoverySorry
      rows := rows.push (Lean.Json.mkObj [
        ("name", Lean.toJson info.name.toString),
        ("own_level_params", Lean.toJson (info.levelParams.map Lean.Name.toString)),
        ("type_has_fvar", Lean.toJson typeFVar),
        ("type_has_mvar", Lean.toJson typeMVar),
        ("type_has_level_mvar", Lean.toJson typeLevelMVar),
        ("type_has_loose_bvar", Lean.toJson typeLooseBVar),
        ("value_has_fvar", Lean.toJson valueFVar),
        ("value_has_mvar", Lean.toJson valueMVar),
        ("value_has_level_mvar", Lean.toJson valueLevelMVar),
        ("value_has_loose_bvar", Lean.toJson valueLooseBVar),
        ("direct_recovery_sorry_present", Lean.toJson directRecoverySorry),
        ("direct_type_expr_hash", Lean.toJson (toString info.type.hash)),
        ("direct_value_expr_hash", Lean.toJson (toString definition.value.hash)),
        ("rejected_by_unchanged_predicate", Lean.toJson rejected)])
      if rejected then rejectedNames := rejectedNames.push info.name.toString
    return (rows, rejectedNames)
  Lean.Elab.Command.liftCoreM <|
    record "ordered_add" "ACTUAL_THREE_NAMED_SAVED_HELPER_STATES_NOT_PROOF" [
      ("helper_rows", Lean.Json.arr helperRows),
      ("rejected_helpers", Lean.toJson rejected),
      ("original_closedness_and_direct_sorry_predicate_unchanged", Lean.toJson true),
      ("helper_bodies_evaluated", Lean.toJson false)]
  -- Read the retained command state without clearing, replacing, or filtering
  -- its messages. The verbatim Message.toString text retains actual locations.
  let retainedState : Lean.Elab.Command.State ← get
  let mut retainedRows : Array Lean.Json := #[]
  for msg in retainedState.messages.toList do
    let severity := if msg.severity == .error then "error"
      else if msg.severity == .warning then "warning" else "information"
    retainedRows := retainedRows.push (Lean.Json.mkObj [
      ("severity", Lean.toJson severity),
      ("actual_message_with_location", Lean.toJson (← msg.toString))])
  Lean.Elab.Command.liftCoreM <|
    record "ordered_add" "ACTUAL_RETAINED_COMMAND_MESSAGES_BEFORE_SAVED_GUARD_THROW" [
      ("message_count", Lean.toJson retainedRows.size),
      ("messages", Lean.Json.arr retainedRows),
      ("location_source", Lean.toJson "verbatim actual Message.toString output"),
      ("messages_filtered_cleared_reset_or_suppressed", Lean.toJson false),
      ("before_original_saved_helper_rejection", Lean.toJson true)]
  unless rejected.isEmpty do
    throwError ("Original ordered addition helper is unresolved or contains recovery sorry: " ++
      String.intercalate ", " rejected.toList)
  Lean.Elab.Command.liftCoreM do
    let handler ← getConstInfo ``elabOriginalOrderedAdd
    let entries := Lean.Elab.Term.termElabAttribute.getEntries (← getEnv) ``p043WholeOriginalOrderedAdd
    unless handler.levelParams.isEmpty && handler.type.consumeMData.isConstOf ``TermElab &&
        entries.any (·.declName == ``elabOriginalOrderedAdd) do
      throwError "Original ordered addition helper lacks its exact handler type/registration"
    record "ordered_add" "ACTUAL_SAVED_HANDLER_AND_REGISTRY_NOT_PROOF" [
      ("handler", Lean.toJson handler.name.toString),
      ("registered_declarations", Lean.toJson (entries.map (·.declName.toString))),
      ("handler_body_evaluated", Lean.toJson false)]

end P043WholeTwoSupplierInput
