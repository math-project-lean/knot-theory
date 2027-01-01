import P043SourceCapsAssembly
import P043SourceLocalInverseOutgoingColumnAssembly
import P043SourceIncomingCanonicalReadPrefix

set_option linter.unusedSectionVars false

/-! Exact original local inverse helper sections; column candidate requiring independent qualification.
The original public statements, proof bytes, namespaces, local instances and options are retained. -/


namespace P043OutgoingStoredProofDiagnostic
private def nameJson : Lean.Name → Lean.Json
  | .anonymous => Lean.Json.mkObj [("tag", Lean.toJson "anonymous")]
  | .str p s => Lean.Json.mkObj [("tag", Lean.toJson "str"),
      ("prefix", nameJson p), ("value", Lean.toJson s)]
  | .num p n => Lean.Json.mkObj [("tag", Lean.toJson "num"),
      ("prefix", nameJson p), ("value", Lean.toJson n)]
private def levelJson : Lean.Level → Lean.Json
  | .zero => Lean.Json.mkObj [("tag", Lean.toJson "zero")]
  | .succ a => Lean.Json.mkObj [("tag", Lean.toJson "succ"), ("arg", levelJson a)]
  | .max a b => Lean.Json.mkObj [("tag", Lean.toJson "max"),
      ("left", levelJson a), ("right", levelJson b)]
  | .imax a b => Lean.Json.mkObj [("tag", Lean.toJson "imax"),
      ("left", levelJson a), ("right", levelJson b)]
  | .param n => Lean.Json.mkObj [("tag", Lean.toJson "param"), ("name", nameJson n)]
  | .mvar id => Lean.Json.mkObj [("tag", Lean.toJson "mvar"), ("name", nameJson id.name)]
private def binderJson : Lean.BinderInfo → Lean.Json := fun bi => Lean.toJson (match bi with
  | .default => "default" | .implicit => "implicit"
  | .strictImplicit => "strictImplicit" | .instImplicit => "instImplicit")
private def exprDag (exprNode : Lean.Expr) (memo : Lean.ExprStructMap Nat)
    (nodes : Array Lean.Json) : Except String (Nat × Lean.ExprStructMap Nat × Array Lean.Json) :=
  if let some id := memo[Lean.ExprStructEq.mk exprNode]? then
    .ok (id, memo, nodes)
  else do
    if nodes.size ≥ 150000 then throw "Literal original type diagnostic exceeded 150000 DAG nodes"
    let (node, memo, nodes) ← match exprNode with
      | .bvar i => pure (Lean.Json.mkObj [("tag", Lean.toJson "bvar"), ("index", Lean.toJson i)], memo, nodes)
      | .fvar id => pure (Lean.Json.mkObj [("tag", Lean.toJson "fvar"), ("name", nameJson id.name)], memo, nodes)
      | .mvar id => pure (Lean.Json.mkObj [("tag", Lean.toJson "mvar"), ("name", nameJson id.name)], memo, nodes)
      | .sort l => pure (Lean.Json.mkObj [("tag", Lean.toJson "sort"), ("level", levelJson l)], memo, nodes)
      | .const n ls => pure (Lean.Json.mkObj [("tag", Lean.toJson "const"),
          ("name", nameJson n), ("display_name", Lean.toJson n.toString),
          ("levels", Lean.Json.arr (ls.toArray.map levelJson))], memo, nodes)
      | .app f a => do
        let (fi, memo, nodes) ← exprDag f memo nodes
        let (ai, memo, nodes) ← exprDag a memo nodes
        pure (Lean.Json.mkObj [("tag", Lean.toJson "app"), ("fn", Lean.toJson fi),
          ("arg", Lean.toJson ai)], memo, nodes)
      | .lam n t b bi => do
        let (ti, memo, nodes) ← exprDag t memo nodes
        let (biNode, memo, nodes) ← exprDag b memo nodes
        pure (Lean.Json.mkObj [("tag", Lean.toJson "lam"), ("name", nameJson n),
          ("display_name", Lean.toJson n.toString), ("binder_info", binderJson bi),
          ("type", Lean.toJson ti), ("body", Lean.toJson biNode)], memo, nodes)
      | .forallE n t b bi => do
        let (ti, memo, nodes) ← exprDag t memo nodes
        let (biNode, memo, nodes) ← exprDag b memo nodes
        pure (Lean.Json.mkObj [("tag", Lean.toJson "forallE"), ("name", nameJson n),
          ("display_name", Lean.toJson n.toString), ("binder_info", binderJson bi),
          ("type", Lean.toJson ti), ("body", Lean.toJson biNode)], memo, nodes)
      | .letE n t v b nonDep => do
        let (ti, memo, nodes) ← exprDag t memo nodes
        let (vi, memo, nodes) ← exprDag v memo nodes
        let (biNode, memo, nodes) ← exprDag b memo nodes
        pure (Lean.Json.mkObj [("tag", Lean.toJson "letE"), ("name", nameJson n),
          ("display_name", Lean.toJson n.toString), ("type", Lean.toJson ti),
          ("value", Lean.toJson vi), ("body", Lean.toJson biNode),
          ("non_dependent", Lean.toJson nonDep)], memo, nodes)
      | .lit (.natVal n) => pure (Lean.Json.mkObj [("tag", Lean.toJson "litNat"),
          ("value", Lean.toJson n)], memo, nodes)
      | .lit (.strVal s) => pure (Lean.Json.mkObj [("tag", Lean.toJson "litString"),
          ("value", Lean.toJson s)], memo, nodes)
      | .mdata _ b => do
        let (biNode, memo, nodes) ← exprDag b memo nodes
        pure (Lean.Json.mkObj [("tag", Lean.toJson "mdata"),
          ("metadata_payload_omitted_not_semantic_identity", Lean.toJson true),
          ("body", Lean.toJson biNode)], memo, nodes)
      | .proj n i b => do
        let (biNode, memo, nodes) ← exprDag b memo nodes
        pure (Lean.Json.mkObj [("tag", Lean.toJson "proj"), ("name", nameJson n),
          ("display_name", Lean.toJson n.toString), ("index", Lean.toJson i),
          ("body", Lean.toJson biNode)], memo, nodes)
    if nodes.size ≥ 150000 then throw "Literal original type diagnostic exceeded 150000 DAG nodes"
    let id := nodes.size
    pure (id, memo.insert (Lean.ExprStructEq.mk exprNode) id, nodes.push node)
termination_by structural exprNode

def rawExpressionsSnapshot (entries : Array (String × Lean.Expr)) : Except String Lean.Json := do
  let mut memo : Lean.ExprStructMap Nat := {}
  let mut nodes : Array Lean.Json := #[]
  let mut roots : Array Lean.Json := #[]
  for (label, value) in entries do
    let (root, nextMemo, nextNodes) ← exprDag value memo nodes
    memo := nextMemo
    nodes := nextNodes
    roots := roots.push (Lean.Json.mkObj [
      ("label", Lean.toJson label), ("root", Lean.toJson root),
      ("has_mvar", Lean.toJson value.hasMVar),
      ("has_level_mvar", Lean.toJson value.hasLevelMVar),
      ("has_fvar", Lean.toJson value.hasFVar),
      ("has_loose_bvar", Lean.toJson value.hasLooseBVars)])
  pure (Lean.Json.mkObj [
    ("roots", Lean.Json.arr roots), ("nodes", Lean.Json.arr nodes),
    ("node_count", Lean.toJson nodes.size), ("node_limit", Lean.toJson (150000 : Nat)),
    ("metadata_payloads_omitted", Lean.toJson true),
    ("open_expressions_are_read_only_diagnostic_data", Lean.toJson true),
    ("formal_pass", Lean.toJson false)])

end P043OutgoingStoredProofDiagnostic

/- This diagnostic observer copies bounded info-severity MessageData.
It preserves the existing message and naming contexts. Only lazy leaves in an
actual diagnostics/reduction counter label receive that original PPContext.
All other lazy leaves retain the missing-context fallback. Processed tree nodes
and retained plain-format text are capped. Current-message scanning and trace
child-list materialization have no separate time or allocation cap. Formatting
and lazy calls also have no time bound; they can execute PPContext.runMetaM.
These capture costs are separate from proof checking. -/
namespace P043OutgoingFinalBoundedDiagnosticInfoCP481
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

syntax (name := p043OutgoingFinalInfoCaptureCP481) "p043_outgoing_final_info_capture_cp481 " str command : command

@[command_elab p043OutgoingFinalInfoCaptureCP481]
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
end P043OutgoingFinalBoundedDiagnosticInfoCP481


section P043SourceLocalInverseAssemblyPart3
set_option maxErrors 1 -- P043_MINIMAL_INVERSE_INSTRUMENTATION

/-! Original helper P043RotationCompactToOutgoingLinear; exact post-import bytes follow. -/
section SourceAssemblyPart5

/-! The actual gC→outgoing-cap inverse column on the unchanged same-Q
selected compact core and the original outgoing physical quotient channel. -/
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
open Set Function Filter Topology Manifold
open scoped ContDiff Manifold Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationCompactToOutgoing
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint ASDCharacteristicNumbers
open KnotHolonomy.FullContracts20261013.ASDNormalConventions
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001
open Geometry.GG02 Geometry.GG02.NormalizedFamily809 Geometry.GG26CanonicalFibre
open P037SameWitness P037PairedNative
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S) (anchor : Circle) (hn : 0<n)
  (w : Paired x d n S hn anchor) (pos : PositiveNormalConvention S)
  (hR : ReductionEndCondition S.bundle S.normalReduction)
  (D26 : GG26Data x d S hS hAb anchor)
local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
local notation "D" => P026Original.ofOriginal x d n S hS hAb pos anchor hn w.Q hR
local notation "QF" => originalCoefficientFamily x d n S hn anchor w hS hAb pos hR
local notation "Core" => P043RotationSelectedCore.Core x d n S hS hAb anchor hn w.Q.D7 (D).D28 (D).D29


attribute [local instance] KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationSelectedSource.instSMulRealSubtypeRawFamilyActualTwoCapAttachmentCompletionNativeNativeOrderedOfNatNatSelectedFibreMemSubmoduleCore_p043SourceInversePrefixAssembly01

/- These local selectors reuse the existing original Submodule.module values.
They define no new fields or scalar action. Their scope ends before the exact
original public forall and function checks below. -/
section OriginalSubmoduleSelectors
p043_full_data_linearity_observe "outgoing_linear_original_source_module"
local instance p043OutgoingOriginalSourceModule : Module ℝ Core :=
  Submodule.module Core

p043_full_data_linearity_observe "outgoing_linear_original_target_module"
local instance p043OutgoingOriginalTargetModule :
    Module ℝ (P043RotationOutgoingPhysicalSource.QuotientCapCore x d n S hS hAb anchor hn w D26 1) :=
  Submodule.module (P043RotationOutgoingPhysicalSource.QuotientCapCore x d n S hS hAb anchor hn w D26 1)

run_cmd do
  let proofNames : Array (String × Lean.Name) := #[
    ("source_proof_1", Lean.Name.str ``p043OutgoingOriginalSourceModule "_proof_1"),
    ("target_proof_1", Lean.Name.str ``p043OutgoingOriginalTargetModule "_proof_1"),
    ("target_proof_2", Lean.Name.str ``p043OutgoingOriginalTargetModule "_proof_2"),
    ("target_proof_3", Lean.Name.str ``p043OutgoingOriginalTargetModule "_proof_3"),
    ("target_proof_4", Lean.Name.str ``p043OutgoingOriginalTargetModule "_proof_4"),
    ("target_proof_5", Lean.Name.str ``p043OutgoingOriginalTargetModule "_proof_5")]
  for (label, name) in proofNames do
    let info ← Lean.getConstInfo name
    let (body?, kind) := match info with
      | .thmInfo value => (some value.value, "theorem")
      | .defnInfo value => (some value.value, "definition")
      | .opaqueInfo value => (some value.value, "opaque")
      | _ => (none, "other")
    let mut expressions : Array (String × Lean.Expr) := #[("stored_type", info.type)]
    if let some body := body? then expressions := expressions.push ("stored_body", body)
    let snapshot ← match P043OutgoingStoredProofDiagnostic.rawExpressionsSnapshot expressions with
      | .ok value => pure value
      | .error message => throwError "{message}"
    pure ()

p043_full_data_linearity_observe "outgoing_column_041"
p043_outgoing_final_info_capture_cp481 "outgoing_linear_041"
def linear : Core→ₗ[ℝ]P043RotationOutgoingPhysicalSource.QuotientCapCore x d n S hS hAb anchor hn w D26 1 := by
  run_tac Lean.Elab.Tactic.withMainContext do
    let goal ← Lean.Elab.Tactic.getMainGoal
    let goalType ← Lean.instantiateMVars (← goal.getType)
    if goalType.hasMVar || goalType.hasLevelMVar || goalType.hasLooseBVars then
      throwError "Outgoing original constructor goal contains unresolved or loose variables"
    let .const mapName mapLevels := goalType.getAppFn.consumeMData
      | throwError "Outgoing original constructor goal is not a literal LinearMap application"
    let mapArgs := goalType.getAppArgs
    unless mapName == ``LinearMap && mapArgs.size == 11 && mapLevels.length == 4 do
      throwError "Outgoing original constructor changed the exact LinearMap arity or universes"
    unless mapArgs[0]!.consumeMData.isConstOf ``Real &&
        mapArgs[1]!.consumeMData.isConstOf ``Real &&
        mapArgs[4]!.consumeMData.getAppFn.isConstOf ``RingHom.id do
      throwError "Outgoing original constructor changed the real identity scalar homomorphism"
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
      #["x", "d", "n", "", "S", "hS", "hAb", "anchor", "hn", "w", "pos", "hR", "D26"]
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
        throwError ("Outgoing original constructor requires a unique exact original local parameter at index " ++
          toString idx ++ ", observed=" ++ toString matchingLocals.size)
      originalArgs := originalArgs.push matchingLocals[0]!
    unless originalArgs.size == 13 do
      throwError "Outgoing original constructor changed the thirteen original arguments"
    let .fvar setupId := originalArgs[4]!.consumeMData
      | throwError "Outgoing original constructor setup is not the original local variable"
    let setupDecl ← setupId.getDecl
    let setupType ← Lean.instantiateMVars setupDecl.type
    let .const setupName setupLevels := setupType.getAppFn.consumeMData
      | throwError "Outgoing original constructor setup is not the original Raw application"
    unless setupName == ``ASDSetup.Raw && setupLevels.length == 1 &&
        !setupType.hasLevelMVar do
      throwError "Outgoing original constructor changed the original Raw universe"
    let coreInfo ← Lean.getConstInfo ``core
    let addInfo ← Lean.getConstInfo ``core_add
    let scalarInfo ← Lean.getConstInfo ``core_smul
    unless coreInfo.levelParams.length == 1 && addInfo.levelParams.length == 1 &&
        scalarInfo.levelParams.length == 1 do
      throwError "Outgoing original constructor supplier universe arity changed"
    match coreInfo, addInfo, scalarInfo with
    | .defnInfo _, .thmInfo _, .thmInfo _ => pure ()
    | _, _, _ => throwError "Outgoing original constructor requires the original function and two laws"
    let f := Lean.mkAppN (Lean.mkConst coreInfo.name setupLevels) originalArgs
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
    Lean.Elab.Tactic.closeMainGoal (Lean.Name.mkSimple "p043_outgoing_original_linear_constructor") value
    pure ()

#print axioms linear
end OriginalSubmoduleSelectors

/- This check is outside the local Module selectors; original ambient instance
selection and all13 original public parameters are required here. -/
p043_full_data_linearity_observe "outgoing_linear_original_full_forall_outside_selectors"
#check (@linear.{u} :
    ∀ (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]
      (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
      (hAb : EndpointIndexContracts.AbelianBoundary S) (anchor : Circle) (hn : 0<n)
      (w : Paired x d n S hn anchor) (pos : PositiveNormalConvention S)
      (hR : ReductionEndCondition S.bundle S.normalReduction)
      (D26 : GG26Data x d S hS hAb anchor),
      P043RotationSelectedCore.Core x d n S hS hAb anchor hn w.Q.D7
        (P026Original.ofOriginal x d n S hS hAb pos anchor hn w.Q hR).D28
        (P026Original.ofOriginal x d n S hS hAb pos anchor hn w.Q hR).D29 →ₗ[ℝ]
      P043RotationOutgoingPhysicalSource.QuotientCapCore x d n S hS hAb anchor hn w D26 1)

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationCompactToOutgoing

end
end SourceAssemblyPart5

end P043SourceLocalInverseAssemblyPart3

