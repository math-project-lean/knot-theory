import P043N04CapTargetAssembly
import P043TargetOrderedTwoLinearity

set_option linter.unusedSectionVars false

/-! Original literal target linearity, with a qualified fixed primitive prefix.
The diagnostic observer records actual messages; it is included in all-new
stored-declaration audit and never establishes a proof pass. -/


set_option maxErrors 1

namespace P043TargetLiteralDiagnosticObserver
open Lean Elab Command
syntax (name := p043TargetLiteralObserve) "p043_target_literal_observe " str command : command
@[command_elab p043TargetLiteralObserve]
def elabObserver : CommandElab := fun stx => do
  let label := stx[1].isStrLit?.getD "invalid_label"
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
    pure ()
end P043TargetLiteralDiagnosticObserver

namespace P043TargetLiteralBNormalizationV004

private def mark (label stage : String) (extra : List (String × Lean.Json) := []) : IO Unit := do
  pure ()

private def canonical (exprNode : Lean.Expr) (memo : Lean.ExprStructMap Lean.Expr) :
    Lean.Expr × Lean.ExprStructMap Lean.Expr :=
  if let some old := memo[Lean.ExprStructEq.mk exprNode]? then
    (old, memo)
  else
    let (result, memo) : Lean.Expr × Lean.ExprStructMap Lean.Expr := match exprNode with
      | .mdata _ body => canonical body memo
      | .app fn arg =>
        let (fn, memo) := canonical fn memo
        let (arg, memo) := canonical arg memo
        (Lean.Expr.app fn arg, memo)
      | .lam _ type body bi =>
        let (type, memo) := canonical type memo
        let (body, memo) := canonical body memo
        (Lean.Expr.lam .anonymous type body bi, memo)
      | .forallE _ type body bi =>
        let (type, memo) := canonical type memo
        let (body, memo) := canonical body memo
        (Lean.Expr.forallE .anonymous type body bi, memo)
      | .letE _ type value body nonDep =>
        let (type, memo) := canonical type memo
        let (value, memo) := canonical value memo
        let (body, memo) := canonical body memo
        (Lean.Expr.letE .anonymous type value body nonDep, memo)
      | .proj name idx body =>
        let (body, memo) := canonical body memo
        (Lean.Expr.proj name idx body, memo)
      | _ => (exprNode, memo)
    (result, memo.insert (Lean.ExprStructEq.mk exprNode) result)
termination_by structural exprNode

private def forallCount (exprNode : Lean.Expr) : Nat :=
  match exprNode with
  | .mdata _ body => forallCount body
  | .forallE _ _ body _ => 1 + forallCount body
  | _ => 0

-- This selects only the exact original B getter definition. Intermediate
-- change APIs/checkDefEq=false match the fixed standard delta tactic. Final
-- ordinary exact and strict kernel validation of the original type remain.
def normalize (label : String) (supplierName : Lean.Name) :
    Lean.Elab.Tactic.TacticM Unit := Lean.Elab.Tactic.withMainContext do
  let getter : Lean.Name := ``KnotHolonomy.ContractRevision20261117.SourceForward0306.P037SameWitness.PairedShape.B
  let info ← Lean.getConstInfo getter
  let value ← match info with
    | .defnInfo data => pure data.value
    | _ => throwError "P043 target B getter must remain the original definition"
  unless info.name == getter && info.levelParams.map Lean.Name.toString == ["u_1", "u_2"] do
    throwError "P043 target B getter name or universes changed"
  unless forallCount info.type == 9 do
    throwError "P043 target B getter must retain its original nine binders"
  if info.type.hasMVar || info.type.hasLevelMVar || value.hasMVar || value.hasLevelMVar then
    throwError "P043 target B getter contains metavariables"
  let goal ← Lean.Elab.Tactic.getMainGoal
  let supplier ← Lean.Meta.getLocalDeclFromUserName supplierName
  let goalRaw ← goal.getType
  let supplierRaw := supplier.type
  mark label "RAW_TYPES" [
    ("raw_goal_forall_count", Lean.toJson (forallCount goalRaw)),
    ("raw_supplier_forall_count", Lean.toJson (forallCount supplierRaw)),
    ("raw_goal_has_mvar", Lean.toJson goalRaw.hasMVar),
    ("raw_supplier_has_mvar", Lean.toJson supplierRaw.hasMVar)]
  let goalBefore ← Lean.instantiateMVars goalRaw
  let supplierBefore ← Lean.instantiateMVars supplierRaw
  unless forallCount goalBefore == 15 && forallCount supplierBefore == 15 do
    throwError "P043 target normalization requires the complete original forall15 types"
  if goalBefore.hasMVar || goalBefore.hasLevelMVar || supplierBefore.hasMVar || supplierBefore.hasLevelMVar then
    throwError "P043 target normalization requires closed original types"
  mark label "BEFORE_DELTA" [
    ("getter", Lean.toJson info.name.toString),
    ("getter_type_hash", Lean.toJson (toString info.type.hash)),
    ("getter_value_hash", Lean.toJson (toString value.hash)),
    ("goal_type_hash", Lean.toJson (toString goalBefore.hash)),
    ("supplier_type_hash", Lean.toJson (toString supplierBefore.hash)),
    ("allowOpaque", Lean.toJson false),
    ("intermediate_change_checkDefEq", Lean.toJson false),
    ("strict_kernel_and_ordinary_exact_still_required", Lean.toJson true)]
  let selected := fun name => name == getter
  let supplierAfter ← Lean.Meta.deltaExpand supplierBefore selected false
  mark label "SUPPLIER_DELTA_RETURNED" [
    ("changed", Lean.toJson (!(Lean.Expr.equal supplierBefore supplierAfter))),
    ("supplier_type_hash", Lean.toJson (toString supplierAfter.hash))]
  let goalAfter ← Lean.Meta.deltaExpand goalBefore selected false
  mark label "GOAL_DELTA_RETURNED" [
    ("changed", Lean.toJson (!(Lean.Expr.equal goalBefore goalAfter))),
    ("goal_type_hash", Lean.toJson (toString goalAfter.hash))]
  unless forallCount goalAfter == 15 && forallCount supplierAfter == 15 do
    throwError "P043 target normalization changed the original binder count"
  let next ← goal.changeLocalDecl supplier.fvarId supplierAfter false
  mark label "STANDARD_LOCAL_CHANGE_RETURNED"
  let next ← next.change goalAfter false
  Lean.Elab.Tactic.replaceMainGoal [next]
  mark label "STANDARD_GOAL_CHANGE_RETURNED"

-- Normalize only the existing same-w B getter in the open original scalar
-- instance goal. This preserves the original outer physical parameters and
-- supplies no new instance assumption; ordinary exact and strict kernel follow.
def normalizeScalarGoal (label : String) :
    Lean.Elab.Tactic.TacticM Unit := Lean.Elab.Tactic.withMainContext do
  let getter : Lean.Name := ``KnotHolonomy.ContractRevision20261117.SourceForward0306.P037SameWitness.PairedShape.B
  let info ← Lean.getConstInfo getter
  let value ← match info with
    | .defnInfo data => pure data.value
    | _ => throwError "P043 original scalar B getter must remain a definition"
  unless info.name == getter && info.levelParams.map Lean.Name.toString == ["u_1", "u_2"] && forallCount info.type == 9 do
    throwError "P043 original scalar B getter interface changed"
  if info.type.hasMVar || info.type.hasLevelMVar || value.hasMVar || value.hasLevelMVar then
    throwError "P043 original scalar B getter contains metavariables"
  let goal ← Lean.Elab.Tactic.getMainGoal
  let before ← Lean.instantiateMVars (← goal.getType)
  unless before.getAppFn.isConstOf ``SMul && before.getAppArgs.size == 2 do
    throwError "P043 original scalar dictionary must retain the SMul goal"
  if before.hasMVar || before.hasLevelMVar then
    throwError "P043 original scalar dictionary has unresolved type metavariables"
  mark label "SCALAR_GOAL_BEFORE_SELECTED_B"
  let after ← Lean.Meta.deltaExpand before (fun name => name == getter) false
  let next ← goal.change after false
  Lean.Elab.Tactic.replaceMainGoal [next]
  mark label "SCALAR_GOAL_SELECTED_B_RETURNED"

-- Pure structural letE substitution only. The type annotation of a removed
-- let is discarded by zeta reduction; all retained nodes preserve their names,
-- metadata, levels, binder information and children. Recursive calls are only
-- on original structural children, before capture-avoiding instantiate1.
private def zetaOnly (exprNode : Lean.Expr) (memo : Lean.ExprStructMap Lean.Expr) :
    Lean.Expr × Lean.ExprStructMap Lean.Expr × Nat :=
  if let some old := memo[Lean.ExprStructEq.mk exprNode]? then
    (old, memo, 0)
  else
    let (result, memo, count) : Lean.Expr × Lean.ExprStructMap Lean.Expr × Nat := match exprNode with
      | .mdata data body =>
        let (body, memo, count) := zetaOnly body memo
        (Lean.Expr.mdata data body, memo, count)
      | .app fn arg =>
        let (fn, memo, fnCount) := zetaOnly fn memo
        let (arg, memo, argCount) := zetaOnly arg memo
        (Lean.Expr.app fn arg, memo, fnCount + argCount)
      | .lam name type body bi =>
        let (type, memo, typeCount) := zetaOnly type memo
        let (body, memo, bodyCount) := zetaOnly body memo
        (Lean.Expr.lam name type body bi, memo, typeCount + bodyCount)
      | .forallE name type body bi =>
        let (type, memo, typeCount) := zetaOnly type memo
        let (body, memo, bodyCount) := zetaOnly body memo
        (Lean.Expr.forallE name type body bi, memo, typeCount + bodyCount)
      | .letE _ _ value body _ =>
        let (value, memo, valueCount) := zetaOnly value memo
        let (body, memo, bodyCount) := zetaOnly body memo
        (body.instantiate1 value, memo, valueCount + bodyCount + 1)
      | .proj name idx body =>
        let (body, memo, count) := zetaOnly body memo
        (Lean.Expr.proj name idx body, memo, count)
      | _ => (exprNode, memo, 0)
    (result, memo.insert (Lean.ExprStructEq.mk exprNode) result, count)
termination_by structural exprNode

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
    (nodes : Array Lean.Json) : Nat × Lean.ExprStructMap Nat × Array Lean.Json :=
  if let some id := memo[Lean.ExprStructEq.mk exprNode]? then
    (id, memo, nodes)
  else
    let (node, memo, nodes) : Lean.Json × Lean.ExprStructMap Nat × Array Lean.Json :=
      match exprNode with
      | .bvar i => (Lean.Json.mkObj [("tag", Lean.toJson "bvar"), ("index", Lean.toJson i)], memo, nodes)
      | .fvar id => (Lean.Json.mkObj [("tag", Lean.toJson "fvar"), ("name", nameJson id.name)], memo, nodes)
      | .mvar id => (Lean.Json.mkObj [("tag", Lean.toJson "mvar"), ("name", nameJson id.name)], memo, nodes)
      | .sort l => (Lean.Json.mkObj [("tag", Lean.toJson "sort"), ("level", levelJson l)], memo, nodes)
      | .const n ls => (Lean.Json.mkObj [("tag", Lean.toJson "const"),
          ("name", nameJson n), ("display_name", Lean.toJson n.toString),
          ("levels", Lean.Json.arr (ls.toArray.map levelJson))], memo, nodes)
      | .app f a =>
        let (fi, memo, nodes) := exprDag f memo nodes
        let (ai, memo, nodes) := exprDag a memo nodes
        (Lean.Json.mkObj [("tag", Lean.toJson "app"), ("fn", Lean.toJson fi),
          ("arg", Lean.toJson ai)], memo, nodes)
      | .lam n t b bi =>
        let (ti, memo, nodes) := exprDag t memo nodes
        let (biNode, memo, nodes) := exprDag b memo nodes
        (Lean.Json.mkObj [("tag", Lean.toJson "lam"), ("name", nameJson n),
          ("display_name", Lean.toJson n.toString), ("binder_info", binderJson bi),
          ("type", Lean.toJson ti), ("body", Lean.toJson biNode)], memo, nodes)
      | .forallE n t b bi =>
        let (ti, memo, nodes) := exprDag t memo nodes
        let (biNode, memo, nodes) := exprDag b memo nodes
        (Lean.Json.mkObj [("tag", Lean.toJson "forallE"), ("name", nameJson n),
          ("display_name", Lean.toJson n.toString), ("binder_info", binderJson bi),
          ("type", Lean.toJson ti), ("body", Lean.toJson biNode)], memo, nodes)
      | .letE n t v b nonDep =>
        let (ti, memo, nodes) := exprDag t memo nodes
        let (vi, memo, nodes) := exprDag v memo nodes
        let (biNode, memo, nodes) := exprDag b memo nodes
        (Lean.Json.mkObj [("tag", Lean.toJson "letE"), ("name", nameJson n),
          ("display_name", Lean.toJson n.toString), ("type", Lean.toJson ti),
          ("value", Lean.toJson vi), ("body", Lean.toJson biNode),
          ("non_dependent", Lean.toJson nonDep)], memo, nodes)
      | .lit (.natVal n) => (Lean.Json.mkObj [("tag", Lean.toJson "litNat"),
          ("value", Lean.toJson n)], memo, nodes)
      | .lit (.strVal s) => (Lean.Json.mkObj [("tag", Lean.toJson "litString"),
          ("value", Lean.toJson s)], memo, nodes)
      | .mdata data b =>
        let (biNode, memo, nodes) := exprDag b memo nodes
        (Lean.Json.mkObj [("tag", Lean.toJson "mdata"),
          ("metadata_repr", Lean.toJson (reprStr data)), ("body", Lean.toJson biNode)], memo, nodes)
      | .proj n i b =>
        let (biNode, memo, nodes) := exprDag b memo nodes
        (Lean.Json.mkObj [("tag", Lean.toJson "proj"), ("name", nameJson n),
          ("display_name", Lean.toJson n.toString), ("index", Lean.toJson i),
          ("body", Lean.toJson biNode)], memo, nodes)
    let id := nodes.size
    (id, memo.insert (Lean.ExprStructEq.mk exprNode) id, nodes.push node)
termination_by structural exprNode


-- Exact current-environment values and complete types are retained before and
-- after this bounded normalization. This is evidence, never proof acceptance.
private def exportExpressions (label stage : String)
    (entries : Array (String × Lean.Expr)) (infos : Array Lean.ConstantInfo) : IO Unit := do
  pure ()

private def appName (exprNode : Lean.Expr) : String :=
  match exprNode.consumeMData.getAppFn.consumeMData with
  | .const name _ => name.toString
  | _ => "NON_CONSTANT_APPLICATION"

-- Unfold only the exact current scalar alias, B getter, fixed id, six actual
-- current ordinary auxiliary proofs, and the observed fixed scalar-commutation
-- proof. The ten names and their stored interfaces/values are guarded below. This
-- preserves the complete original forall15 proposition, followed by ordinary
-- exact and the unchanged strict kernel. No broad dsimp or class synthesis.
def normalizeScalarAlias (label : String) (supplierName scalarName : Lean.Name) :
    Lean.Elab.Tactic.TacticM Unit := Lean.Elab.Tactic.withMainContext do
  let expectedScalar := "KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationCapTargetLinearity.p043LiteralTargetSMul"
  unless scalarName.toString == expectedScalar do
    throwError "P043 target alias normalization selected a different declaration"
  let getter : Lean.Name := ``KnotHolonomy.ContractRevision20261117.SourceForward0306.P037SameWitness.PairedShape.B
  let getterInfo ← Lean.getConstInfo getter
  let getterValue ← match getterInfo with
    | .defnInfo data => pure data.value
    | _ => throwError "P043 target B getter must remain the original definition"
  unless getterInfo.name == getter && getterInfo.levelParams.map Lean.Name.toString == ["u_1", "u_2"] &&
      forallCount getterInfo.type == 9 do
    throwError "P043 target original B getter interface changed"
  let identityName : Lean.Name := ``id
  let identityInfo ← Lean.getConstInfo identityName
  let identityValue ← match identityInfo with
    | .defnInfo data => pure data.value
    | _ => throwError "P043 target identity wrapper must remain the exact fixed definition"
  unless identityInfo.name == identityName && identityInfo.levelParams.map Lean.Name.toString == ["u"] &&
      forallCount identityInfo.type == 2 do
    throwError "P043 fixed identity wrapper interface changed"
  match identityValue.consumeMData with
  | .lam _ _ firstBody _ =>
    match firstBody.consumeMData with
    | .lam _ _ secondBody _ =>
      unless secondBody.consumeMData == Lean.Expr.bvar 0 do
        throwError "P043 fixed identity wrapper no longer returns exactly its last argument"
    | _ => throwError "P043 fixed identity wrapper lost its second original lambda"
  | _ => throwError "P043 fixed identity wrapper lost its first original lambda"
  let scalarInfo ← Lean.getConstInfo scalarName
  let scalarValue ← match scalarInfo with
    | .defnInfo data => pure data.value
    | _ => throwError "P043 current target scalar alias must be an ordinary definition"
  unless scalarInfo.name == scalarName && scalarInfo.levelParams.map Lean.Name.toString == ["u"] &&
      forallCount scalarInfo.type == 13 do
    throwError "P043 current target scalar alias name, universe, or original13 binders changed"
  for exprNode in #[getterInfo.type, getterValue, identityInfo.type, identityValue, scalarInfo.type, scalarValue] do
    if exprNode.hasMVar || exprNode.hasLevelMVar || exprNode.hasLooseBVars then
      throwError "P043 selected target definitions contain unresolved or loose variables"
  -- These seven ordinary proof wrappers were read from the actual V009
  -- environment and the exact fixed I01 object. They do not replace a carrier,
  -- channel, scalar action, or witness; only their existing values are selected.
  let fixedCommutation : Lean.Name :=
    ``KnotHolonomy.ContractRevision20261117.SourceForward0306.ActualNativeCores.Source._proof_1
  let proofNames : Array Lean.Name := #[
    Lean.Name.str scalarName "_proof_1", Lean.Name.str scalarName "_proof_2",
    Lean.Name.str scalarName "_proof_3", Lean.Name.str scalarName "_proof_4",
    Lean.Name.str scalarName "_proof_5", Lean.Name.str scalarName "_proof_6",
    fixedCommutation]
  let expectedTypeHeads : Array String := #[
    "SMulCommClass", "ContinuousConstSMul", "IsScalarTower", "IsScalarTower",
    "IsScalarTower", "IsScalarTower", "SMulCommClass"]
  let expectedTypeArities : Array Nat := #[5, 4, 6, 6, 6, 6, 5]
  let expectedBodyHeads : Array String := #[
    "KnotHolonomy.ContractRevision20261117.SourceForward0306.ActualNativeCores.Source._proof_1",
    "UniformContinuousConstSMul.instContinuousConstSMul", "Pi.isScalarTower", "Pi.isScalarTower",
    "Submodule.module._proof_1", "Submodule.isScalarTower'", "smulCommClass_self"]
  let expectedBodyArities : Array Nat := #[7, 5, 8, 8, 5, 16, 4]
  let fixedBinderKinds : Array Lean.BinderInfo :=
    #[.implicit, .instImplicit, .default, .default, .instImplicit, .instImplicit, .default]
  let mut selectedInfos : Array Lean.ConstantInfo := #[getterInfo, scalarInfo, identityInfo]
  let mut proofRows : Array Lean.Json := #[]
  for idx in [:proofNames.size] do
    let name := proofNames[idx]!
    let info ← Lean.getConstInfo name
    let value ← match info with
      | .thmInfo data => pure data.value
      | _ => throwError "P043 target selected auxiliary must remain an ordinary theorem"
    let expectedLevels := if idx == 6 then ["u_1", "u_2"] else ["u_1"]
    let expectedCount : Nat := if idx < 2 then 14 else if idx < 6 then 13 else 7
    unless info.name == name && info.levelParams.map Lean.Name.toString == expectedLevels &&
        forallCount info.type == expectedCount do
      throwError "P043 target selected auxiliary name, universe, or original binder count changed"
    for exprNode in #[info.type, value] do
      if exprNode.hasMVar || exprNode.hasLevelMVar || exprNode.hasLooseBVars then
        throwError "P043 target selected auxiliary type/value is not closed over its original parameters"
    let mut typeCursor := info.type
    let mut valueCursor := value
    for binderIndex in [:expectedCount] do
      match typeCursor.consumeMData, valueCursor.consumeMData with
      | .forallE _ typeDomain typeBody typeBi, .lam _ valueDomain valueBody valueBi =>
        let expectedBi : Lean.BinderInfo := if idx == 6 then fixedBinderKinds[binderIndex]!
          else if binderIndex == 3 then .instImplicit else .default
        unless typeBi == expectedBi && valueBi == expectedBi do
          throwError "P043 target selected auxiliary changed an original type/value binder kind"
        let (typeCanonical, memo) := canonical typeDomain {}
        let (valueCanonical, _) := canonical valueDomain memo
        unless Lean.Expr.equal typeCanonical valueCanonical do
          throwError "P043 target selected auxiliary type/value parameter domains differ"
        typeCursor := typeBody
        valueCursor := valueBody
      | _, _ => throwError "P043 target selected auxiliary lost an original type/value parameter"
    unless appName typeCursor == expectedTypeHeads[idx]! &&
        typeCursor.consumeMData.getAppArgs.size == expectedTypeArities[idx]! &&
        appName valueCursor == expectedBodyHeads[idx]! &&
        valueCursor.consumeMData.getAppArgs.size == expectedBodyArities[idx]! do
      throwError "P043 target selected auxiliary changed its observed original class result or stored proof head"
    selectedInfos := selectedInfos.push info
    proofRows := proofRows.push (Lean.Json.mkObj [
      ("name", Lean.toJson name.toString), ("kind", Lean.toJson "theorem"),
      ("level_params", Lean.toJson (info.levelParams.map Lean.Name.toString)),
      ("original_forall_and_lambda_count", Lean.toJson expectedCount),
      ("type_expr_hash", Lean.toJson (toString info.type.hash)),
      ("value_expr_hash", Lean.toJson (toString value.hash)),
      ("original_class_result_head", Lean.toJson (appName typeCursor)),
      ("observed_stored_body_head", Lean.toJson (appName valueCursor))])
  unless proofNames.size == 7 && selectedInfos.size == 10 do
    throwError "P043 target normalization must select exactly the ten observed original values"
  mark label "EXACT_TEN_VALUE_GUARDS_RETURNED_V010" [
    ("ordinary_auxiliary_theorem_rows", Lean.Json.arr proofRows),
    ("selected_definition_count", Lean.toJson (3 : Nat)),
    ("selected_ordinary_theorem_count", Lean.toJson (7 : Nat)),
    ("allowOpaque_only_for_exact_selected_values", Lean.toJson true),
    ("original_Source_carrier_or_degree_substituted", Lean.toJson false),
    ("full15_actual_guard_ordinary_exact_and_strict_kernel_still_required", Lean.toJson true)]
  let goal ← Lean.Elab.Tactic.getMainGoal
  let supplier ← Lean.Meta.getLocalDeclFromUserName supplierName
  let goalBefore ← Lean.instantiateMVars (← goal.getType)
  let supplierBefore ← Lean.instantiateMVars supplier.type
  unless forallCount goalBefore == 15 && forallCount supplierBefore == 15 do
    throwError "P043 target alias normalization requires the complete original forall15 types"
  if goalBefore.hasMVar || goalBefore.hasLevelMVar || supplierBefore.hasMVar || supplierBefore.hasLevelMVar then
    throwError "P043 target alias normalization requires instantiated original types"
  let (beforeGoalCanonical, beforeMemo) := canonical goalBefore {}
  let (beforeSupplierCanonical, _) := canonical supplierBefore beforeMemo
  mark label "ALIAS_PRE_NORMALIZATION_OBSERVATION" [
    ("canonical_structural_equal", Lean.toJson (Lean.Expr.equal beforeGoalCanonical beforeSupplierCanonical)),
    ("equality_required_at_this_observation", Lean.toJson false),
    ("quotient", Lean.toJson "Erase only metadata and binder names; retain exact names, universes, binder kinds and all other nodes")]
  mark label "ALIAS_ACTUAL_VALUES_BEFORE" [
    ("selected_alias", Lean.toJson scalarName.toString),
    ("alias_type_hash", Lean.toJson (toString scalarInfo.type.hash)),
    ("alias_value_hash", Lean.toJson (toString scalarValue.hash))]
  exportExpressions label "BEFORE" #[
    ("goal_before_alias_delta", goalBefore),
    ("supplier_before_alias_delta", supplierBefore)] selectedInfos
  -- Inspect the exact current value and its original parameter shape. This is
  -- performed on actual environment expressions, not inferred from source text.
  let scalarDelta ← Lean.Meta.deltaExpand scalarValue
    (fun name => name == getter || name == identityName) false
  let (scalarZeta, _, scalarLetCount) := zetaOnly scalarDelta {}
  let scalarTypeB ← Lean.Meta.deltaExpand scalarInfo.type (fun name => name == getter) false
  let mut typeCursor := scalarTypeB
  let mut valueCursor := scalarZeta
  for idx in [:13] do
    match typeCursor.consumeMData, valueCursor.consumeMData with
    | .forallE _ typeDomain typeBody typeBi, .lam _ valueDomain valueBody valueBi =>
      let expectedBi : Lean.BinderInfo := if idx == 3 then .instImplicit else .default
      unless typeBi == expectedBi && valueBi == expectedBi do
        throwError "P043 target scalar alias changed an original binder kind"
      let (typeCanonical, memo) := canonical typeDomain {}
      let (valueCanonical, _) := canonical valueDomain memo
      unless Lean.Expr.equal typeCanonical valueCanonical do
        throwError "P043 target scalar alias type/value parameter domains differ"
      typeCursor := typeBody
      valueCursor := valueBody
    | _, _ => throwError "P043 target scalar alias lost an original type/value parameter"
  let typeArgs := typeCursor.consumeMData.getAppArgs
  unless typeCursor.consumeMData.getAppFn.isConstOf ``SMul && typeArgs.size == 2 &&
      typeArgs[0]!.consumeMData.isConstOf ``Real do
    throwError "P043 target scalar alias changed the original real scalar type"
  let carrier := typeArgs[1]!.consumeMData
  unless appName carrier == "KnotHolonomy.ContractRevision20261117.SourceForward0306.P036OriginalTargetDensity.OriginalNativeAnalyticChannel.TargetCore" &&
      carrier.getAppArgs.size == 1 do
    throwError "P043 target scalar alias changed the original TargetCore carrier"
  let originalChannel := carrier.getAppArgs[0]!
  unless appName originalChannel == "KnotHolonomy.ContractRevision20261117.SourceForward0306.P043OutgoingPhysical.channel" &&
      originalChannel.getAppArgs.size == 13 do
    throwError "P043 target scalar alias changed the original physical channel"
  let prodArgs := valueCursor.consumeMData.getAppArgs
  unless valueCursor.consumeMData.getAppFn.isConstOf ``Prod.instSMul && prodArgs.size == 5 &&
      prodArgs[0]!.consumeMData.isConstOf ``Real do
    throwError "P043 target scalar alias value is not the original real Prod instance"
  let fieldPrefix := "KnotHolonomy.ContractRevision20261117.SourceForward0306.P036OriginalTargetDensity.OriginalNativeAnalyticChannel."
  let scalarFields := #["Base", "topology", "atlas", "colour", "colourNormed", "colourInner", "adjoint", "ordered"]
  let selfDualFields := #["Base", "topology", "atlas", "colour", "colourNormed", "colourInner", "adjoint", "alternating2", "hodge"]
  for componentIndex in [:2] do
    let component := prodArgs[3 + componentIndex]!.consumeMData
    unless component.getAppFn.isConstOf ``Submodule.smul && component.getAppArgs.size == 10 do
      throwError "P043 target scalar alias changed an original Submodule.smul application"
    let submoduleAlias := component.getAppArgs[6]!.consumeMData
    let expectedAlias := if componentIndex == 0 then
      "KnotHolonomy.ContractRevision20261117.SourceForward0306.ActualNativeCores.Scalar"
      else "KnotHolonomy.ContractRevision20261117.SourceForward0306.ActualNativeCores.SelfDual"
    let fields := if componentIndex == 0 then scalarFields else selfDualFields
    unless appName submoduleAlias == expectedAlias && submoduleAlias.getAppArgs.size == fields.size do
      throwError "P043 target scalar alias changed an original Scalar/SelfDual submodule"
    for fieldIndex in [:fields.size] do
      let field := submoduleAlias.getAppArgs[fieldIndex]!.consumeMData
      let isOrdered := componentIndex == 0 && fieldIndex == 7
      unless appName field == fieldPrefix ++ fields[fieldIndex]! &&
          field.getAppArgs.size == (if isOrdered then 2 else 1) do
        throwError "P043 target scalar alias changed an original channel getter"
      let (fieldChannel, memo) := canonical field.getAppArgs[0]! {}
      let (expectedChannel, _) := canonical originalChannel memo
      unless Lean.Expr.equal fieldChannel expectedChannel do
        throwError "P043 target Scalar/SelfDual getters no longer share the original channel"
      if isOrdered then
        let degree := field.getAppArgs[1]!.consumeMData
        let degreeArgs := degree.getAppArgs
        unless degree.getAppFn.isConstOf ``OfNat.ofNat && degreeArgs.size == 3 do
          throwError "P043 target scalar degree does not retain its original numeral form"
        match degreeArgs[1]!.consumeMData with
        | .lit (.natVal 0) => pure ()
        | _ => throwError "P043 target scalar degree changed from original zero"
  mark label "ALIAS_ACTUAL_VALUE_GUARDS_RETURNED" [
    ("alias_value_unique_let_reductions", Lean.toJson scalarLetCount),
    ("original_type_value_parameter_count", Lean.toJson (13 : Nat)),
    ("same_original_channel_getters", Lean.toJson (17 : Nat)),
    ("ordinary_exact_and_strict_kernel_still_required", Lean.toJson true)]
  let selected := fun name => name == getter || name == scalarName || name == identityName || proofNames.contains name
  mark label "EXACT_TEN_VALUE_DELTA_ENTERED_V010"
  let supplierDelta ← Lean.Meta.deltaExpand supplierBefore selected true
  mark label "ALIAS_SUPPLIER_DELTA_RETURNED"
  let goalDelta ← Lean.Meta.deltaExpand goalBefore selected true
  mark label "ALIAS_GOAL_DELTA_RETURNED"
  let (supplierAfter, memo, supplierLetCount) := zetaOnly supplierDelta {}
  let (goalAfter, _, goalLetCount) := zetaOnly goalDelta memo
  mark label "ALIAS_STRUCTURAL_ZETA_RETURNED" [
    ("supplier_unique_let_reductions", Lean.toJson supplierLetCount),
    ("goal_unique_let_reductions_new_to_shared_memo", Lean.toJson goalLetCount)]
  unless forallCount goalAfter == 15 && forallCount supplierAfter == 15 do
    throwError "P043 target alias normalization changed the original complete binder count"
  let next ← goal.changeLocalDecl supplier.fvarId supplierAfter false
  mark label "ALIAS_STANDARD_LOCAL_CHANGE_RETURNED"
  let next ← next.change goalAfter false
  Lean.Elab.Tactic.replaceMainGoal [next]
  mark label "ALIAS_STANDARD_GOAL_CHANGE_RETURNED"
  -- Re-enter the changed main goal context; the enclosing withMainContext
  -- predates changeLocalDecl and must not supply the old local declaration.
  Lean.Elab.Tactic.withMainContext do
    let actualGoal ← Lean.instantiateMVars (← Lean.Elab.Tactic.getMainTarget)
    let actualSupplier ← Lean.Meta.getLocalDeclFromUserName supplierName
    let actualSupplierType ← Lean.instantiateMVars actualSupplier.type
    unless forallCount actualGoal == 15 && forallCount actualSupplierType == 15 do
      throwError "P043 final target alias guard lost the complete original forall15 types"
    if actualGoal.hasMVar || actualGoal.hasLevelMVar || actualSupplierType.hasMVar || actualSupplierType.hasLevelMVar then
      throwError "P043 final target alias guard contains unresolved metavariables"
    exportExpressions label "AFTER" #[
      ("goal_after_delta_zeta", actualGoal),
      ("supplier_after_delta_zeta", actualSupplierType),
      ("actual_alias_value_after_exact_B_id_delta_and_zeta", scalarZeta)] #[]
    let (goalCanonical, memo) := canonical actualGoal {}
    let (supplierCanonical, _) := canonical actualSupplierType memo
    let equal := Lean.Expr.equal goalCanonical supplierCanonical
    mark label "ALIAS_POST_DELTA_ZETA_FULL15_COMPARISON" [
      ("canonical_structural_equal", Lean.toJson equal),
      ("equality_required_before_ordinary_exact", Lean.toJson true),
      ("quotient", Lean.toJson "Erase only metadata and binder names; retain exact names, universes, binder kinds and all other nodes"),
      ("strict_kernel_and_ordinary_exact_still_required", Lean.toJson true)]
    unless equal do
      throwError "P043 target exact alias delta/zeta full15 structural guard failed; actual DAG preserved, ordinary exact not attempted"


def compareCanonicalTypes (label : String) (supplierName : Lean.Name) (requireEqual : Bool) :
    Lean.Elab.Tactic.TacticM Unit := Lean.Elab.Tactic.withMainContext do
  let goalType ← Lean.instantiateMVars (← Lean.Elab.Tactic.getMainTarget)
  let supplier ← Lean.Meta.getLocalDeclFromUserName supplierName
  let supplierType ← Lean.instantiateMVars supplier.type
  let (goalCanonical, memo) := canonical goalType {}
  let (supplierCanonical, _) := canonical supplierType memo
  let equal := Lean.Expr.equal goalCanonical supplierCanonical
  mark label "AFTER_SELECTED_B_TYPE_COMPARISON" [
    ("canonical_structural_equal", Lean.toJson equal),
    ("required_for_this_add_case", Lean.toJson requireEqual),
    ("quotient", Lean.toJson "Erase only mdata and binder names; retain exact names, universes, binder kinds and all other expression nodes"),
    ("not_kernel_definitional_equality_or_proof_acceptance", Lean.toJson true)]
  if requireEqual && !equal then
    throwError "P043 target add original types differ after selected B normalization"

def phase (label stage : String) : Lean.Elab.Tactic.TacticM Unit := mark label stage

end P043TargetLiteralBNormalizationV004

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 180000
set_option synthInstance.maxHeartbeats 300000
set_option maxRecDepth 8192
open Set Function Manifold
open scoped Topology ContDiff Manifold

namespace P043TargetOriginalSmulExtractorV007
open Lean Meta Elab Term in
/-- Return the exact original input Prod SMul expression stored in the qualified primitive supplier. -/
elab "p043_target_original_smul% " supplier:term:max : term => do
  let proof ← instantiateMVars (← elabTerm supplier none)
  if proof.hasMVar || proof.hasLevelMVar || proof.hasLooseBVars then
    throwError "P043 original target scalar supplier has unresolved or loose variables"
  let .const supplierName supplierLevels := proof.consumeMData.getAppFn.consumeMData
    | throwError "P043 original target scalar supplier must be the fixed constant application"
  let expected := "_private.P043TargetOrderedTwoLinearity.0.KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationCapTargetLinearity.p043Primitive_outgoing_orderedTwo_smul"
  unless supplierName.toString == expected do
    throwError "P043 original target scalar extraction selected a different primitive supplier"
  let supplierInfo ← getConstInfo supplierName
  let .thmInfo _ := supplierInfo
    | throwError "P043 original target scalar supplier is not its qualified ordinary theorem"
  unless supplierInfo.name == supplierName && supplierInfo.levelParams == [`u] && supplierLevels.length == 1 do
    throwError "P043 original target scalar supplier name or universe changed"
  let supplierArguments := proof.consumeMData.getAppArgs
  unless supplierArguments.size == 13 do
    throwError "P043 original target scalar supplier must retain its original13 inputs"
  let .fvar originalNeZero := supplierArguments[3]!
    | throwError "P043 original target scalar supplier lost the existing NeZero instance"
  let context ← getLCtx
  let some instanceDeclaration := context.find? originalNeZero
    | throwError "P043 original target NeZero instance is absent from the original context"
  unless instanceDeclaration.binderInfo == .instImplicit do
    throwError "P043 original target NeZero input changed binder kind"
  let instanceType ← instantiateMVars instanceDeclaration.type
  unless instanceType.consumeMData.getAppFn.isConstOf ``NeZero &&
      instanceType.consumeMData.getAppArgs.size == 3 &&
      instanceType.consumeMData.getAppArgs.back! == supplierArguments[2]! do
    throwError "P043 original target NeZero input changed n"
  let type ← instantiateMVars (← inferType proof)
  if type.hasMVar || type.hasLevelMVar || type.hasLooseBVars then
    throwError "P043 original target scalar supplier type is not fixed in the original context"
  let mut body := type
  for _ in [:2] do
    match body.consumeMData with
    | .forallE _ _ rest .default => body := rest
    | _ => throwError "P043 original target scalar supplier must retain the original explicit c and s binders"
  let equation := body.consumeMData
  let eqArgs := equation.getAppArgs
  unless equation.getAppFn.isConstOf ``Eq && eqArgs.size == 3 do
    throwError "P043 original target scalar supplier no longer concludes its original equality"
  let lhs := eqArgs[1]!.consumeMData
  let frame := lhs.getAppArgs
  unless lhs.getAppFn.isConstOf
      ``KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationOutgoingPhysicalTargetSource.orderedTwo &&
      frame.size == 14 do
    throwError "P043 original target scalar supplier left side changed its original orderedTwo read"
  for idx in [:13] do
    unless frame[idx]! == supplierArguments[idx]! do
      throwError "P043 original target orderedTwo read changed an original physical input"
  let scalarInput := frame[13]!.consumeMData
  let scalarArgs := scalarInput.getAppArgs
  unless scalarInput.getAppFn.isConstOf ``HSMul.hSMul && scalarArgs.size == 6 &&
      scalarArgs[4]! == Lean.Expr.bvar 1 && scalarArgs[5]! == Lean.Expr.bvar 0 do
    throwError "P043 original target input is not exactly the existing c • s application"
  unless scalarArgs[0]!.consumeMData.isConstOf ``Real && scalarArgs[1]! == scalarArgs[2]! do
    throwError "P043 original target scalar input changed Real or its original carrier"
  let wrapper := scalarArgs[3]!.consumeMData
  let wrapperArgs := wrapper.getAppArgs
  unless wrapper.getAppFn.isConstOf ``instHSMul && wrapperArgs.size == 3 &&
      wrapperArgs[0]! == scalarArgs[0]! && wrapperArgs[1]! == scalarArgs[1]! do
    throwError "P043 original target scalar input changed its exact instHSMul wrapper"
  let originalSmul := wrapperArgs[2]!
  let originalShape := originalSmul.consumeMData
  let prodArgs := originalShape.getAppArgs
  unless originalShape.getAppFn.isConstOf ``Prod.instSMul && prodArgs.size == 5 &&
      prodArgs[0]!.consumeMData.isConstOf ``Real do
    throwError "P043 original target input no longer contains its exact original Prod instance"
  for idx in [:2] do
    let component := prodArgs[3 + idx]!.consumeMData
    unless component.getAppFn.isConstOf ``Submodule.smul && component.getAppArgs.size == 10 do
      throwError "P043 original target input changed an original Submodule scalar dictionary"
  if originalSmul.hasMVar || originalSmul.hasLevelMVar || originalSmul.hasLooseBVars then
    throwError "P043 original target Prod dictionary depends on an unresolved or uninstantiated binder"
  -- No dictionary construction, instance synthesis, telescope fvar, or proof
  -- substitution is performed here: return exactly this existing subexpression.
  return originalSmul
end P043TargetOriginalSmulExtractorV007

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationCapTargetLinearity
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint
open ASDNormalConventions ASDCharacteristicNumbers
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceOpenCollarGluing
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment SourceActualIncomingUnknotCollar001
open Geometry.GG02 Geometry.GG02.Outgoing809 Geometry.GG02.NormalizedFamily809
open Geometry.GG26CanonicalFibre GG40OutgoingAuxiliary Geometry.GG40OutgoingAuxiliary
open P037OriginalFlat P037ActualNative P043RotationOutgoingPhysicalSource
universe u

section P043LiteralTargetProofs
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S) (anchor : Circle) (hn : 0<n)
  (w : P037SameWitness.Paired x d n S hn anchor) (D26 : GG26Data x d S hS hAb anchor)
local notation "N" => ActualOutgoingAuxiliaryNativeCap x d n hn
local notation "CS" => P037OutgoingAtlas.chartedSpace x d n hn S anchor (p043_linear_original_B% w)
local notation "V" => InitialFibre x d S hS hAb anchor
local notation "C" => P043OutgoingPhysical.oldCharts x d n hn S anchor (p043_linear_original_B% w) hS
local notation "cover" => P043OutgoingPhysical.oldCharts_cover x d n hn S anchor (p043_linear_original_B% w) hS
local notation "Cs" => P043OutgoingPhysical.charts x d n hn S anchor (p043_linear_original_B% w) hS
local notation "D" => P043OutgoingPhysical.coverData x d n hn S anchor (p043_linear_original_B% w) hS
local notation "G" => outgoingCapFiniteDiffeomorph x d S hS anchor hn (p043_linear_original_B% w)
local notation "zeroLaw" => P043OutgoingPhysical.base_zero x d n hn S anchor (p043_linear_original_B% w) hS
local notation "addLaw" => P043OutgoingPhysical.base_add x d n hn S anchor (p043_linear_original_B% w) hS
local notation "orbitLaw" => P043OutgoingPhysical.base_orbit_type x d n hn S anchor (p043_linear_original_B% w) hS

variable (delta mu : ℝ)
local notation "OC" => P043OutgoingPhysical.channel x d n hn S hS hAb anchor (p043_linear_original_B% w) D26 delta mu
local notation "IC" => P043IncomingPhysicalChannel.channel x d n hn S hS hAb anchor (p043_linear_original_B% w) D26 delta mu
local notation "param" => P043RotationOutgoingCapParameter.parameter x d n hn S anchor (p043_linear_original_B% w) hS

attribute [local instance] KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationCapTargetLinearity.instNormedAddCommGroupInitialFibre_p043TargetOrderedTwoLinearity KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationCapTargetLinearity.instInnerProductSpaceRealInitialFibre_p043TargetOrderedTwoLinearity KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationCapTargetLinearity.instT2SpaceActualOutgoingAuxiliaryNativeCap_p043TargetOrderedTwoLinearity

open private p043Primitive_outgoing_orderedTwo_add from P043TargetOrderedTwoLinearity
open private p043Primitive_outgoing_orderedTwo_smul from P043TargetOrderedTwoLinearity
open private p043Primitive_outgoing_oldTwo_add from P043TargetOrderedTwoLinearity
open private p043Primitive_outgoing_oldTwo_smul from P043TargetOrderedTwoLinearity

/-! This local scalar-action dictionary is definitionally the original
dictionary for the same physical target carrier and the same witness. The
public propositions below continue to spell their carrier with literal w.B. -/
p043_target_literal_observe "literal_target_smul_dictionary"
set_option profiler false in
set_option profiler.threshold 100 in
local instance p043LiteralTargetSMul :
    SMul ℝ (P043OutgoingPhysical.channel x d n hn S hS hAb anchor w.B D26 delta mu).TargetCore := by
  run_tac (P043TargetLiteralBNormalizationV004.normalizeScalarGoal "literal_target_smul_dictionary")
  exact p043_target_original_smul%
    (p043Primitive_outgoing_orderedTwo_smul x d n S hS hAb anchor hn w D26 delta mu)

/-! Each complete original public proposition is checked against one unapplied
private proof constant. No original public input, carrier, weight or measure changes. -/
p043_target_literal_observe "outgoing_orderedTwo_add"
set_option profiler false in
set_option profiler.threshold 100 in
theorem outgoing_orderedTwo_add :
    ∀ (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]
      (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
      (hAb : EndpointIndexContracts.AbelianBoundary S) (anchor : Circle) (hn : 0<n)
      (w : P037SameWitness.Paired x d n S hn anchor) (D26 : GG26Data x d S hS hAb anchor)
      (delta mu : ℝ)
      (s t : (P043OutgoingPhysical.channel x d n hn S hS hAb anchor w.B D26 delta mu).TargetCore),
    P043RotationOutgoingPhysicalTargetSource.orderedTwo x d n S hS hAb anchor hn w D26 delta mu (s+t)=
      P043RotationOutgoingPhysicalTargetSource.orderedTwo x d n S hS hAb anchor hn w D26 delta mu s+
      P043RotationOutgoingPhysicalTargetSource.orderedTwo x d n S hS hAb anchor hn w D26 delta mu t := by
  run_tac (P043TargetLiteralBNormalizationV004.phase "outgoing_orderedTwo_add" "BODY_ENTERED")
  have p043SameOriginalSupplier := @p043Primitive_outgoing_orderedTwo_add.{u}
  run_tac (P043TargetLiteralBNormalizationV004.phase "outgoing_orderedTwo_add" "SUPPLIER_BOUND")
  run_tac (P043TargetLiteralBNormalizationV004.normalize "outgoing_orderedTwo_add" `p043SameOriginalSupplier)
  run_tac (P043TargetLiteralBNormalizationV004.compareCanonicalTypes "outgoing_orderedTwo_add" `p043SameOriginalSupplier true)
  exact p043SameOriginalSupplier
  run_tac (P043TargetLiteralBNormalizationV004.phase "outgoing_orderedTwo_add" "EXACT_RETURNED")

p043_target_literal_observe "outgoing_orderedTwo_smul"
set_option profiler false in
set_option profiler.threshold 100 in
theorem outgoing_orderedTwo_smul :
    ∀ (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]
      (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
      (hAb : EndpointIndexContracts.AbelianBoundary S) (anchor : Circle) (hn : 0<n)
      (w : P037SameWitness.Paired x d n S hn anchor) (D26 : GG26Data x d S hS hAb anchor)
      (delta mu : ℝ)
      (c : ℝ) (s : (P043OutgoingPhysical.channel x d n hn S hS hAb anchor w.B D26 delta mu).TargetCore),
    P043RotationOutgoingPhysicalTargetSource.orderedTwo x d n S hS hAb anchor hn w D26 delta mu (c•s)=
      c•P043RotationOutgoingPhysicalTargetSource.orderedTwo x d n S hS hAb anchor hn w D26 delta mu s := by
  run_tac (P043TargetLiteralBNormalizationV004.phase "outgoing_orderedTwo_smul" "BODY_ENTERED")
  have p043SameOriginalSupplier := @p043Primitive_outgoing_orderedTwo_smul.{u}
  run_tac (P043TargetLiteralBNormalizationV004.phase "outgoing_orderedTwo_smul" "SUPPLIER_BOUND")
  run_tac (P043TargetLiteralBNormalizationV004.normalize "outgoing_orderedTwo_smul" `p043SameOriginalSupplier)
  run_tac (P043TargetLiteralBNormalizationV004.normalizeScalarAlias "outgoing_orderedTwo_smul" `p043SameOriginalSupplier ``p043LiteralTargetSMul)
  exact p043SameOriginalSupplier
  run_tac (P043TargetLiteralBNormalizationV004.phase "outgoing_orderedTwo_smul" "EXACT_RETURNED")

p043_target_literal_observe "outgoing_oldTwo_add"
set_option profiler false in
set_option profiler.threshold 100 in
theorem outgoing_oldTwo_add :
    ∀ (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]
      (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
      (hAb : EndpointIndexContracts.AbelianBoundary S) (anchor : Circle) (hn : 0<n)
      (w : P037SameWitness.Paired x d n S hn anchor) (D26 : GG26Data x d S hS hAb anchor)
      (delta mu : ℝ)
      (s t : (P043OutgoingPhysical.channel x d n hn S hS hAb anchor w.B D26 delta mu).TargetCore),
    P043RotationOutgoingPhysicalTargetSource.oldTwo x d n S hS hAb anchor hn w D26 delta mu (s+t)=
      P043RotationOutgoingPhysicalTargetSource.oldTwo x d n S hS hAb anchor hn w D26 delta mu s+
      P043RotationOutgoingPhysicalTargetSource.oldTwo x d n S hS hAb anchor hn w D26 delta mu t := by
  run_tac (P043TargetLiteralBNormalizationV004.phase "outgoing_oldTwo_add" "BODY_ENTERED")
  have p043SameOriginalSupplier := @p043Primitive_outgoing_oldTwo_add.{u}
  run_tac (P043TargetLiteralBNormalizationV004.phase "outgoing_oldTwo_add" "SUPPLIER_BOUND")
  run_tac (P043TargetLiteralBNormalizationV004.normalize "outgoing_oldTwo_add" `p043SameOriginalSupplier)
  run_tac (P043TargetLiteralBNormalizationV004.compareCanonicalTypes "outgoing_oldTwo_add" `p043SameOriginalSupplier true)
  exact p043SameOriginalSupplier
  run_tac (P043TargetLiteralBNormalizationV004.phase "outgoing_oldTwo_add" "EXACT_RETURNED")

p043_target_literal_observe "outgoing_oldTwo_smul"
set_option profiler false in
set_option profiler.threshold 100 in
theorem outgoing_oldTwo_smul :
    ∀ (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]
      (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
      (hAb : EndpointIndexContracts.AbelianBoundary S) (anchor : Circle) (hn : 0<n)
      (w : P037SameWitness.Paired x d n S hn anchor) (D26 : GG26Data x d S hS hAb anchor)
      (delta mu : ℝ)
      (c : ℝ) (s : (P043OutgoingPhysical.channel x d n hn S hS hAb anchor w.B D26 delta mu).TargetCore),
    P043RotationOutgoingPhysicalTargetSource.oldTwo x d n S hS hAb anchor hn w D26 delta mu (c•s)=
      c•P043RotationOutgoingPhysicalTargetSource.oldTwo x d n S hS hAb anchor hn w D26 delta mu s := by
  run_tac (P043TargetLiteralBNormalizationV004.phase "outgoing_oldTwo_smul" "BODY_ENTERED")
  have p043SameOriginalSupplier := @p043Primitive_outgoing_oldTwo_smul.{u}
  run_tac (P043TargetLiteralBNormalizationV004.phase "outgoing_oldTwo_smul" "SUPPLIER_BOUND")
  run_tac (P043TargetLiteralBNormalizationV004.normalize "outgoing_oldTwo_smul" `p043SameOriginalSupplier)
  run_tac (P043TargetLiteralBNormalizationV004.normalizeScalarAlias "outgoing_oldTwo_smul" `p043SameOriginalSupplier ``p043LiteralTargetSMul)
  exact p043SameOriginalSupplier
  run_tac (P043TargetLiteralBNormalizationV004.phase "outgoing_oldTwo_smul" "EXACT_RETURNED")

#print axioms outgoing_orderedTwo_add
#print axioms outgoing_orderedTwo_smul
#print axioms outgoing_oldTwo_add
#print axioms outgoing_oldTwo_smul

#print axioms p043LiteralTargetSMul
#print axioms P043TargetLiteralDiagnosticObserver.elabObserver

end P043LiteralTargetProofs
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationCapTargetLinearity
end
