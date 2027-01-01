import P043OriginalOutgoingPhysicalForward

namespace P043OutgoingPhysicalValueTiming
open Lean
/-- Timing evidence only; this function cannot qualify a declaration. -/
def recordEvent (event : String) (fields : List (String × Json) := []) : IO Unit := do
  pure ()
end P043OutgoingPhysicalValueTiming

namespace P043OutgoingPhysicalValueDiagnosticObserver
open Lean Elab Command
syntax (name := p043OutgoingPhysicalValueObserve) "p043_outgoing_physical_value_observe " str command : command
@[command_elab p043OutgoingPhysicalValueObserve]
def elabObserver : CommandElab := fun stx => do
  let label := stx[1].isStrLit?.getD "invalid_label"
  let commandStartMs ← IO.monoMsNow
  try
    elabCommand stx[2]
  finally
    let st : Lean.Elab.Command.State ← get
    let mut rows : Array Lean.Json := #[]
    let mut errors : Nat := 0
    let mut warnings : Nat := 0
    for msg in st.messages.toList do
      if msg.severity == .error then
        errors := errors + 1
        rows := rows.push (Lean.Json.mkObj [("severity", Lean.toJson "error"),
          ("text", Lean.toJson (← msg.toString))])
      else if msg.severity == .warning then
        warnings := warnings + 1
        rows := rows.push (Lean.Json.mkObj [("severity", Lean.toJson "warning"),
          ("text", Lean.toJson (← msg.toString))])
    let commandEndMs ← IO.monoMsNow
    P043OutgoingPhysicalValueTiming.recordEvent "observer_return" [
      ("declaration", Lean.toJson label), ("errors", Lean.toJson errors),
      ("warnings", Lean.toJson warnings), ("command_start_ms", Lean.toJson commandStartMs),
      ("command_end_ms", Lean.toJson commandEndMs),
      ("command_elapsed_ms", Lean.toJson (commandEndMs - commandStartMs)),
      ("scope", Lean.toJson "ordinary_command_elaboration_and_kernel_finishing_mixed")]
    pure ()
end P043OutgoingPhysicalValueDiagnosticObserver

namespace P043OutgoingPhysicalStoredValueType
open Lean Meta Elab Term in
elab "p043_outgoing_stored_pointwise_type% " t:term:max : term => do
  let value ← elabTerm t none
  synthesizeSyntheticMVarsNoPostponing
  let value ← instantiateMVars value
  let .const name levels := value.consumeMData
    | throwError "Outgoing stored-value header requires an unapplied original constant"
  unless name == ``KnotHolonomy.ContractRevision20261117.SourceForward0306.P043OriginalOutgoingPhysicalForward.targetLinear do
    throwError "Outgoing stored-value header changed the original map"
  let info ← getConstInfo name
  let .defnInfo original := info
    | throwError "Original outgoing targetLinear must be an existing definition"
  unless levels.length == original.levelParams.length do
    throwError "Original outgoing universe arity changed"
  let originalType := original.type.instantiateLevelParams original.levelParams levels
  let originalValue := original.value.instantiateLevelParams original.levelParams levels
  if value.hasMVar || originalType.hasMVar || originalValue.hasMVar then
    throwError "Unresolved metavariables in original outgoing declaration"
  return ← forallTelescope originalType (fun xs mapType => do
    unless xs.size == 17 do
      throwError "Original outgoing targetLinear must retain all seventeen binders"
    unless mapType.getAppFn.isConstOf ``LinearMap && mapType.getAppArgs.size == 11 do
      throwError "Original outgoing result is not its stored LinearMap"
    let mapArgs := mapType.getAppArgs
    -- Exactly seventeen beta steps of the existing value, not general reduction.
    let mut appliedValue := originalValue
    for x in xs do
      let .lam _ _ body _ := appliedValue.consumeMData
        | throwError "Original outgoing definition lost a stored lambda"
      appliedValue := body.instantiate1 x
    let .letE letName _ letValue letBody _ := appliedValue.consumeMData
      | throwError "Original outgoing value lost its hDescent let"
    unless letName == `hDescent do
      throwError "Original outgoing value has a different let binding"
    -- The original value has one let and exactly two explicit id applications.
    let mut rhsMap := letBody.instantiate1 letValue
    for _ in [:2] do
      unless rhsMap.consumeMData.isAppOfArity ``id 2 do
        throwError "Original outgoing value changed an explicit id wrapper"
      rhsMap := rhsMap.consumeMData.getAppArgs[1]!
    unless rhsMap == letValue && rhsMap.getAppFn.isConstOf
        ``KnotHolonomy.ContractRevision20261117.SourceForward0306.P043CoreCapCylinderRefinementTargetMonoid.descendLinear &&
        rhsMap.getAppArgs.size == 39 do
      throwError "Original outgoing value is not its exact thirty-nine-argument descent"
    let lhsMap := mkAppN (mkConst name levels) xs
    -- These are the pinned ordinary LinearMap.toAddHom/AddHom.toFun projections.
    -- No new operation instance, class search, proof term or declaration is built.
    withLocalDeclD `s mapArgs[5]! fun s => do
      let lhs := mkApp (.proj ``AddHom 0 (.proj ``LinearMap 0 lhsMap)) s
      let rhs := mkApp (.proj ``AddHom 0 (.proj ``LinearMap 0 rhsMap)) s
      let equality ← mkEq lhs rhs
      let type ← mkForallFVars (xs.push s) equality (usedOnly := false)
      if type.hasMVar || type.hasFVar || type.hasLooseBVars then
        throwError "Outgoing stored-value equality is not a closed eighteen-binder type"
      return type) (cleanupAnnotations := false)
end P043OutgoingPhysicalStoredValueType


/-! Ordinary pointwise equality for the exact saved outgoing physical map.
This new helper creates no map and retains every original parameter. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 300000
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043OriginalOutgoingPhysicalForward
universe u

-- Exact value of the existing qualified physical target map; no new map is defined.
section

p043_outgoing_physical_value_observe "outgoing_stored_value_theorem"
theorem targetLinear_value :
    p043_outgoing_stored_pointwise_type% (@targetLinear.{u}) := by
  run_tac do
    P043OutgoingPhysicalValueTiming.recordEvent "body_begin"
    pure ()
  intro x d n inst S hS hAb hPositive anchor hn w D26 Ra R2 R0 delta mu s
  run_tac do
    P043OutgoingPhysicalValueTiming.recordEvent "rfl_begin"
    pure ()
  rfl
  run_tac do
    P043OutgoingPhysicalValueTiming.recordEvent "rfl_return"
    pure ()

p043_outgoing_physical_value_observe "outgoing_stored_value_exact_spine_guard"
run_cmd do
  let originalInfo ← Lean.getConstInfo ``targetLinear
  let .defnInfo original := originalInfo
    | throwError "Original outgoing map is no longer a definition"
  let theoremInfo ← Lean.getConstInfo ``targetLinear_value
  let .thmInfo theoremValue := theoremInfo
    | throwError "Outgoing value equality is not an ordinary theorem"
  unless theoremValue.levelParams == original.levelParams do
    throwError "Outgoing value equality changed original universe parameters"
  let mut originalType := original.type
  let mut actualType := theoremValue.type
  let mut originalValue := original.value
  let mut rows : Array Lean.Json := #[]
  for idx in [:17] do
    let .forallE originalName originalDomain originalBody originalBI := originalType.consumeMData
      | throwError "Original outgoing map has fewer than seventeen binders"
    let .forallE actualName actualDomain actualBody actualBI := actualType.consumeMData
      | throwError "Outgoing value equality lost an original binder"
    unless actualName == originalName && actualDomain == originalDomain && actualBI == originalBI do
      throwError "Outgoing value equality changed a complete original binder"
    let .lam _ _ valueBody _ := originalValue.consumeMData
      | throwError "Original outgoing value lost a lambda"
    rows := rows.push (Lean.Json.mkObj [
      ("index", Lean.toJson idx), ("name", Lean.toJson actualName.toString),
      ("binder_info", Lean.toJson (reprStr actualBI)),
      ("domain_hash", Lean.toJson (toString actualDomain.hash))])
    originalType := originalBody
    actualType := actualBody
    originalValue := valueBody
  unless originalType.getAppFn.isConstOf ``LinearMap && originalType.getAppArgs.size == 11 do
    throwError "Original outgoing stored result changed"
  let mapArgs := originalType.getAppArgs
  let .forallE inputName inputType result inputBI := actualType.consumeMData
    | throwError "Outgoing value equality is missing the eighteenth input binder"
  unless inputName == `s && inputBI == Lean.BinderInfo.default && inputType == mapArgs[5]! do
    throwError "Outgoing value equality changed the exact original input carrier"
  let .letE letName _ letValue letBody _ := originalValue.consumeMData
    | throwError "Original outgoing value no longer has its hDescent let"
  unless letName == `hDescent do
    throwError "Original outgoing hDescent name changed"
  let mut rhsMap := letBody.instantiate1 letValue
  for _ in [:2] do
    unless rhsMap.consumeMData.isAppOfArity ``id 2 do
      throwError "Original outgoing explicit id spine changed"
    rhsMap := rhsMap.consumeMData.getAppArgs[1]!
  unless rhsMap == letValue && rhsMap.getAppFn.isConstOf
      ``P043CoreCapCylinderRefinementTargetMonoid.descendLinear && rhsMap.getAppArgs.size == 39 do
    throwError "Original outgoing descent value or arguments changed"
  let mut args : Array Lean.Expr := #[]
  for idx in [:17] do
    args := args.push (.bvar (17 - idx))
  let lhsMap := Lean.mkAppN (Lean.mkConst original.name
    (original.levelParams.map Lean.Level.param)) args
  let rhsMapUnderInput := rhsMap.liftLooseBVars 0 1
  let lhs := Lean.mkApp (.proj ``AddHom 0 (.proj ``LinearMap 0 lhsMap)) (.bvar 0)
  let rhs := Lean.mkApp (.proj ``AddHom 0 (.proj ``LinearMap 0 rhsMapUnderInput)) (.bvar 0)
  let result := result.consumeMData
  unless result.getAppFn.isConstOf ``Eq && result.getAppArgs.size == 3 do
    throwError "Outgoing value equality has extra binders or is not an equality"
  let equalityArgs := result.getAppArgs
  unless equalityArgs[0]! == (mapArgs[6]!).liftLooseBVars 0 1 &&
      equalityArgs[1]! == lhs && equalityArgs[2]! == rhs do
    throwError "Outgoing value equality changed its exact original carrier or endpoints"
  pure ()

-- An independent literal eighteen-binder consumer check remains a mandatory
-- final gate, together with source-free reimport and the all-stored axiom audit.



end
#print axioms targetLinear_value
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043OriginalOutgoingPhysicalForward
