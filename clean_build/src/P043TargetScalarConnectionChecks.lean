import P043CapSourceComponentLinearity
import P043TargetScalarReadback
import P043TargetLiteralTwoLinearity
import P043OriginalOutgoingScalarAdd
import P043OriginalOutgoingScalarSmul

set_option linter.unusedSectionVars false

/-! Stable ordinary scalar projection/read suppliers for the same original N04 target.
The complete original public eight statements, full19 and literal guards are
retained before their first use in the sole required consumer
P043RotationWholeTargetMaps. This module alone does not close that public obligation. -/

set_option maxErrors 1


/- This diagnostic observer copies bounded info-severity MessageData.
It preserves the existing message and naming contexts. Only lazy leaves in an
actual diagnostics/reduction counter label receive that original PPContext.
All other lazy leaves retain the missing-context fallback. Processed tree nodes
and retained plain-format text are capped. Current-message scanning and trace
child-list materialization have no separate time or allocation cap. Formatting
and lazy calls also have no time bound; they can execute PPContext.runMetaM.
These capture costs are separate from proof checking. -/
namespace P043TargetBoundedDiagnosticInfoV026
open Lean Elab Command

def captureMessageData (root : MessageData) : BaseIO Json := do
  let captureStart ← IO.monoMsNow
  let mut todo : List (Nat × MessageData × Option MessageDataContext ×
      Option NamingContext × Bool × Bool) := [(0, root, none, none, false, false)]
  let mut rows : Array Json := #[]
  let mut characters : Nat := 0
  let mut droppedChildren : Nat := 0
  let mut omittedTextLeaves : Nat := 0
  let mut lazyFallbacks : Nat := 0
  let mut contextualCounterCalls : Nat := 0
  let mut missingCounterContexts : Nat := 0
  for _ in [:512] do
    match todo with
    | [] => pure ()
    | (parent, node, messageContext, namingContext, inDiagnostics, counterLabel) :: tail =>
      todo := tail
      let index := rows.size + 1
      let mut fields : List (String × Json) :=
        [("node", toJson index), ("parent", toJson parent)]
      let mut nextMessageContext := messageContext
      let mut nextNamingContext := namingContext
      let mut nextInDiagnostics := inDiagnostics
      let mut children : List (MessageData × Bool) := []
      match node with
      | .ofFormatWithInfos info =>
        let text := toString info.fmt
        let size := text.length
        fields := fields ++ [("kind", toJson "plain_format"), ("characters", toJson size)]
        if size <= 8192 && characters + size <= 65536 then
          fields := fields ++ [("text", toJson text)]
          characters := characters + size
        else
          omittedTextLeaves := omittedTextLeaves + 1
          fields := fields ++ [("text_omitted_by_limit", toJson true)]
      | .trace data label entries =>
        fields := fields ++ [("kind", toJson "trace"),
          ("class", toJson data.cls.toString), ("original_children", toJson entries.size)]
        nextInDiagnostics := inDiagnostics || data.cls == `diag
        let isCounterLabel := inDiagnostics && data.cls == `reduction && entries.isEmpty
        children := (label, isCounterLabel) :: (entries.toList.take 64).map (fun child => (child, false))
        droppedChildren := droppedChildren + (entries.size - 64)
      | .withContext ctx body =>
        fields := fields ++ [("kind", toJson "message_context_preserved")]
        nextMessageContext := some ctx
        children := [(body, counterLabel)]
      | .withNamingContext ctx body =>
        fields := fields ++ [("kind", toJson "naming_context_preserved")]
        nextNamingContext := some ctx
        children := [(body, counterLabel)]
      | .group body =>
        fields := fields ++ [("kind", toJson "group")]
        children := [(body, counterLabel)]
      | .nest amount body =>
        fields := fields ++ [("kind", toJson "nest"), ("amount", toJson amount)]
        children := [(body, counterLabel)]
      | .tagged name body =>
        fields := fields ++ [("kind", toJson "tagged"), ("tag", toJson name.toString)]
        children := [(body, counterLabel)]
      | .compose left right =>
        fields := fields ++ [("kind", toJson "compose")]
        children := [(left, counterLabel), (right, counterLabel)]
      | .ofOriginatingSyntax _ body =>
        fields := fields ++ [("kind", toJson "syntax_skipped")]
        children := [(body, counterLabel)]
      | .ofWidget _ body =>
        fields := fields ++ [("kind", toJson "widget_skipped")]
        children := [(body, counterLabel)]
      | .ofGoal _ =>
        fields := fields ++ [("kind", toJson "goal_not_rendered")]
      | .ofLazy force _ =>
        let ppContext : Option PPContext := if counterLabel then
          match messageContext, namingContext with
          | some ctx, some nctx => some (MessageData.mkPPContext nctx ctx)
          | _, _ => none
        else none
        if ppContext.isSome then
          contextualCounterCalls := contextualCounterCalls + 1
        else
          lazyFallbacks := lazyFallbacks + 1
          if counterLabel then
            missingCounterContexts := missingCounterContexts + 1
        let value ← force ppContext
        match Dynamic.get? MessageData value with
        | some body =>
          fields := fields ++ [("kind", toJson "lazy_message_data"),
            ("diagnostic_reduction_counter_label", toJson counterLabel),
            ("original_message_and_naming_context_supplied", toJson ppContext.isSome)]
          children := [(body, counterLabel)]
        | none =>
          fields := fields ++ [("kind", toJson "lazy_non_message_data"),
            ("diagnostic_reduction_counter_label", toJson counterLabel),
            ("original_message_and_naming_context_supplied", toJson ppContext.isSome)]
      let kept := children.take (512 - todo.length)
      droppedChildren := droppedChildren + (children.length - kept.length)
      todo := todo ++ kept.map (fun child =>
        (index, child.1, nextMessageContext, nextNamingContext, nextInDiagnostics, child.2))
      rows := rows.push (Json.mkObj fields)
  let captureFinish ← IO.monoMsNow
  return Json.mkObj [
    ("nodes", Json.arr rows), ("node_limit", toJson (512 : Nat)),
    ("pending_nodes_after_limit", toJson todo.length),
    ("dropped_children", toJson droppedChildren),
    ("omitted_text_leaves", toJson omittedTextLeaves),
    ("captured_text_characters", toJson characters),
    ("lazy_missing_context_fallbacks", toJson lazyFallbacks),
    ("original_context_reduction_counter_lazy_calls", toJson contextualCounterCalls),
    ("counter_lazy_calls_missing_original_context", toJson missingCounterContexts),
    ("only_reduction_counter_labels_receive_original_ppcontext", toJson true),
    ("lazy_or_formatting_call_time_bounded", toJson false),
    ("list_scan_or_materialization_time_or_allocation_bounded", toJson false),
    ("capture_start_monotonic_ms", toJson captureStart),
    ("capture_finish_monotonic_ms", toJson captureFinish),
    ("capture_interval_is_proof_or_kernel_time", toJson false)]

syntax (name := p043TargetInfoCaptureV026) "p043_target_info_capture_v026 " str command : command

@[command_elab p043TargetInfoCaptureV026]
def elabInfoCapture : CommandElab := fun stx => do
  let label := stx[1].isStrLit?.getD "invalid_label"
  let options ← getOptions
  let optionEnabled := Lean.diagnostics.get options
  let optionThreshold := Lean.diagnostics.threshold.get options
  try
    elabCommand stx[2]
  finally
    let state : Lean.Elab.Command.State ← get
    let captureStart ← IO.monoMsNow
    let mut errorsBeforeCapture : Nat := 0
    let mut warningsBeforeCapture : Nat := 0
    for message in state.messages.toList do
      if message.severity == .error then
        errorsBeforeCapture := errorsBeforeCapture + 1
      if message.severity == .warning then
        warningsBeforeCapture := warningsBeforeCapture + 1
    pure ()
    let mut infoCount : Nat := 0
    let mut captures : Array Json := #[]
    for message in state.messages.toList do
      if message.severity != .error && message.severity != .warning then
        infoCount := infoCount + 1
        if captures.size < 4 then
          captures := captures.push (← captureMessageData message.data)
    let captureFinish ← IO.monoMsNow
    pure ()
end P043TargetBoundedDiagnosticInfoV026


namespace P043TargetProjectionStages
open Lean Elab Tactic

private def expressionSpine (expression : Expr) : Json :=
  let expression := expression.consumeMData
  Json.mkObj [
    ("hash", toJson (toString expression.hash)),
    ("head", toJson (expression.getAppFn.constName?.map Name.toString)),
    ("arity", toJson expression.getAppArgs.size),
    ("arguments", Json.arr (expression.getAppArgs.map fun argument =>
      let argument := argument.consumeMData
      Json.mkObj [
        ("hash", toJson (toString argument.hash)),
        ("head", toJson (argument.getAppFn.constName?.map Name.toString)),
        ("arity", toJson argument.getAppArgs.size)]))]

def record (label : String) (selected : Array Name) : TacticM Unit := do
  let goal ← getMainGoal
  let rows ← goal.withContext do
    let mut rows : Array Json := #[]
    for declaration in (← getLCtx) do
      if selected.contains declaration.userName then
        let actualType ← instantiateMVars declaration.type
        rows := rows.push (Json.mkObj [
          ("local_name", toJson declaration.userName.toString),
          ("actual_type", expressionSpine actualType),
          ("actual_type_arguments", Json.arr (actualType.getAppArgs.map expressionSpine))])
    return rows
  pure ()
end P043TargetProjectionStages

namespace P043TargetStoredReadProjection
open Lean Meta Elab Term

/- Read the exact existing scalar-linearity endpoint. No new arithmetic
dictionary or alternate physical readback is synthesized here. The resulting
ordinary rfl/congrArg/Eq.trans proof still undergoes normal kernel checking. -/
private def storedParts (proof : Expr) : TermElabM (Expr × Expr × Expr) := do
  let type ← instantiateMVars (← inferType proof)
  let type := type.consumeMData
  let equalityArgs := type.getAppArgs
  unless type.getAppFn.isConstOf ``Eq && equalityArgs.size == 3 do
    throwError "Stored original scalar supplier did not return an equality"
  let left := equalityArgs[1]!.consumeMData.headBeta.consumeMData
  let scalarArgs := left.getAppArgs
  unless left.getAppFn.isConstOf
      ``KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationOutgoingTensorSource.scalar &&
      scalarArgs.size == 13 do
    throwError "Stored original scalar supplier changed its exact scalar spine"
  let core := scalarArgs[10]!.consumeMData.headBeta.consumeMData
  let coreArgs := core.getAppArgs
  unless core.getAppFn.isConstOf
      ``KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationOutgoingPhysicalSource.oldCore &&
      coreArgs.size == 13 do
    throwError "Stored original scalar supplier changed its exact oldCore spine"
  let input := coreArgs[12]!
  let carrier ← instantiateMVars (← inferType input)
  let read ← withLocalDeclD `storedCore carrier fun a => do
    let atCore := mkAppN core.getAppFn (coreArgs.set! 12 a)
    let atScalar := mkAppN left.getAppFn (scalarArgs.set! 10 atCore)
    mkLambdaFVars #[a] atScalar
  if carrier.hasMVar || input.hasMVar || read.hasMVar then
    throwError "Unresolved metavariables in the exact stored scalar readback"
  return (carrier, input, read)

elab "p043_target_stored_projection% " h:term:max " at " p:term:max : term => do
  let proof ← elabTerm h none
  synthesizeSyntheticMVarsNoPostponing
  let proof ← instantiateMVars proof
  let (carrier, input, _) ← storedParts proof
  let projected ← elabTermEnsuringType p (some carrier)
  synthesizeSyntheticMVarsNoPostponing
  let projected ← instantiateMVars projected
  let level ← getLevel carrier
  return mkApp3 (mkConst ``Eq [level]) carrier projected input

elab "p043_target_stored_read_map% " h:term:max : term => do
  let proof ← elabTerm h none
  synthesizeSyntheticMVarsNoPostponing
  let proof ← instantiateMVars proof
  let (_, _, read) ← storedParts proof
  return read

open Lean.Elab.Tactic in
def assertExactMiddle (label : String) (readName linearName : Name) : TacticM Unit := do
  let goal ← getMainGoal
  goal.withContext do
    let mut readTypeOption : Option Expr := none
    let mut linearTypeOption : Option Expr := none
    for declaration in (← getLCtx) do
      if declaration.userName == readName then
        readTypeOption := some (← instantiateMVars declaration.type)
      if declaration.userName == linearName then
        linearTypeOption := some (← instantiateMVars declaration.type)
    let some readTypeRaw := readTypeOption | throwError "Missing stored readback proof"
    let some linearTypeRaw := linearTypeOption | throwError "Missing original scalar-linearity proof"
    let readType := readTypeRaw.consumeMData
    let linearType := linearTypeRaw.consumeMData
    let ra := readType.getAppArgs
    let la := linearType.getAppArgs
    unless readType.getAppFn.isConstOf ``Eq && linearType.getAppFn.isConstOf ``Eq &&
        ra.size == 3 && la.size == 3 do
      throwError "Stored middle-endpoint guard expected two ordinary equalities"
    let right := ra[2]!.consumeMData.headBeta.consumeMData
    let left := la[1]!.consumeMData.headBeta.consumeMData
    unless right == left do
      throwError "Stored scalar middle endpoints differ after head beta reduction"
    pure ()
end P043TargetStoredReadProjection

set_option maxHeartbeats 1800000 in
def P043TargetStoredReadProjection.guardScalarAliases
    (pairs : Array (Lean.Name × Lean.Name × Bool)) : Lean.Elab.Command.CommandElabM Unit := do
  let normalizeLevels : Lean.Expr → Lean.Expr := Lean.Expr.replace fun e =>
    match e with
    | .sort level =>
      let normalized := level.normalize
      if normalized == level then none else some (.sort normalized)
    | .const name levels =>
      let normalized := levels.map Lean.Level.normalize
      if normalized == levels then none else some (.const name normalized)
    | _ => none
  let mut rows : Array Lean.Json := #[]
  for (privateName, publicName, isSmul) in pairs do
    let privateInfo ← Lean.getConstInfo privateName
    let publicInfo ← Lean.getConstInfo publicName
    let .defnInfo _ := privateInfo
      | throwError "Fixed scalar supplier private proof must be an ordinary definition"
    let .thmInfo publicData := publicInfo
      | throwError "Fixed scalar supplier export must be an ordinary theorem"
    unless normalizeLevels privateInfo.type == normalizeLevels publicInfo.type &&
        privateInfo.levelParams == publicInfo.levelParams &&
        privateInfo.levelParams == [Lean.Name.mkSimple "u"] do
      throwError "Fixed scalar supplier alias changed its whole type or universe"
    unless publicData.value.consumeMData == Lean.Expr.const privateInfo.name
        (privateInfo.levelParams.map Lean.Level.param) do
      throwError "Fixed scalar supplier alias is not the unapplied private proof"
    let expected : Array String :=
      #["x", "d", "n", "", "S", "hS", "hAb", "anchor", "hn", "w", "D26", "delta", "mu"] ++
      (if isSmul then #["c", "s", "q", "z"] else #["s", "t", "q", "z"])
    let mut rest := publicInfo.type
    let mut binderRows : Array Lean.Json := #[]
    for i in [:expected.size] do
      let .forallE name domain body bi := rest.consumeMData
        | throwError "Fixed scalar supplier lost an explicit original input"
      if i == 3 then
        unless bi == Lean.BinderInfo.instImplicit &&
            domain.getAppFn.isConstOf ``NeZero &&
            domain.getAppArgs.back!.consumeMData == Lean.Expr.bvar 0 do
          throwError "Fixed scalar supplier changed its NeZero n binder"
      else
        unless bi == Lean.BinderInfo.default && name == Lean.Name.mkSimple expected[i]! do
          throwError "Fixed scalar supplier changed binder order, name or kind"
      binderRows := binderRows.push (Lean.Json.mkObj [
        ("name", Lean.toJson name.toString), ("binder_info", Lean.toJson (reprStr bi)),
        ("domain_hash", Lean.toJson (toString domain.hash))])
      rest := body
    let mut letCount := 0
    for _ in [:4] do
      match rest.consumeMData with
      | .letE _ _ value body _ =>
        rest := body.instantiate1 value
        letCount := letCount + 1
      | _ => pure ()
    let result := rest.consumeMData.headBeta.consumeMData
    unless result.getAppFn.isConstOf ``Eq && result.getAppArgs.size == 3 do
      throwError "Fixed scalar supplier must retain its complete ordinary equality"
    rows := rows.push (Lean.Json.mkObj [
      ("private_name", Lean.toJson privateInfo.name.toString),
      ("public_name", Lean.toJson publicInfo.name.toString),
      ("own_universe_parameters", Lean.toJson (publicInfo.levelParams.map Lean.Name.toString)),
      ("foralls", Lean.toJson expected.size), ("trailing_lets", Lean.toJson letCount),
      ("binders", Lean.Json.arr binderRows),
      ("value_exact_unapplied_private_constant", Lean.toJson true),
      ("type_equal_after_only_universe_normalization", Lean.toJson true)])
  pure ()

