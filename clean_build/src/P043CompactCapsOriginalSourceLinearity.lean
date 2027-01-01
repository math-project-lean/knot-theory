import P043CapSourceComponentLinearity
import P043OriginalOutgoingInverseTensor
import P043RotationTensorPostSmooth
import P043OriginalOutgoingAxisTensor
import P043NativeCoreLocalReading
import P043RotationOriginalLocalCore
import P043SourceInverseAssembly02
import P043OriginalOutgoingLocalColour
import P043OriginalOutgoingBandParameter
import P043SourceCapsAssembly
import P043RotationSelectedCoreReadback
import P043RotationSelectedCoreLinearity
import P043RotationCanonicalLinearity
import P043RotationCompactFullData
import P043SourceInversePrefixAssembly01
import P043RotationCompactOriginal
import P043RotationSelectedRoundtrip
import P043RotationCompactToIncoming
import P043OriginalIncomingCylinderRegular
import P043OriginalIncomingClockFrame
import P043OriginalIncomingPhysicalForward
import P043OriginalOutgoingCylinderRegular
import P043RotationOutgoingInteriorAtlas
import P043RotationCanonicalSourceReadbacks
import P043RotationOrderedBetaTransport
import P043RotationCanonicalWeightedReadback
import P043NativeCoreDenseWeight
import P043SumElimTransport
import P043SumElimPointwiseTransport
import P043ProductSumElimPointwiseTransport
import P043CapUnionOneOperationTransport
import P043CapProductUnionOneOperationTransport

set_option linter.unusedSectionVars false


namespace P043LocalCapsExactAppsMemo
open Lean

private abbrev Cache := ExprStructMap (Array Expr)

/-- Traverse each distinct subtree once, preserving all ordered occurrences. -/
private def collectAux (wanted : Name) (e : Expr) (cache : Cache) : Array Expr × Cache :=
  if let some hits := cache[ExprStructEq.mk e]? then
    (hits, cache)
  else
    let here := if e.getAppFn.isConstOf wanted && e.getAppArgs.size == 15 then #[e] else #[]
    let result : Array Expr × Cache :=
      match e with
      | .app f a =>
        let (left, cache) := collectAux wanted f cache
        let (right, cache) := collectAux wanted a cache
        (here ++ left ++ right, cache)
      | .lam _ type body _ | .forallE _ type body _ =>
        let (left, cache) := collectAux wanted type cache
        let (right, cache) := collectAux wanted body cache
        (here ++ left ++ right, cache)
      | .letE _ type value body _ =>
        let (first, cache) := collectAux wanted type cache
        let (second, cache) := collectAux wanted value cache
        let (third, cache) := collectAux wanted body cache
        (here ++ first ++ second ++ third, cache)
      | .mdata _ body => collectAux wanted body cache
      | .proj _ _ body =>
        let (hits, cache) := collectAux wanted body cache
        (here ++ hits, cache)
      | _ => (here, cache)
    (result.1, result.2.insert (ExprStructEq.mk e) result.1)
termination_by structural e

def exactApps (wanted : Name) (e : Expr) : Array Expr :=
  (collectAux wanted e {}).1

end P043LocalCapsExactAppsMemo

namespace P043LocalCapsDiagnosticObserver
open Lean Elab Command
syntax (name := p043LocalCapsObserve) "p043_local_caps_observe " str command : command
@[command_elab p043LocalCapsObserve]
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
end P043LocalCapsDiagnosticObserver

namespace P043LocalCapsWholeConstantType
open Lean Meta Elab Term in
elab "p043_local_caps_whole_type% " t:term:max : term => do
  let value ← elabTerm t none
  synthesizeSyntheticMVarsNoPostponing
  let value ← instantiateMVars value
  let .const _ _ := value.consumeMData
    | throwError "Whole type header requires an unapplied constant"
  let type ← instantiateMVars (← inferType value)
  if value.hasMVar || type.hasMVar then
    throwError "Unresolved metavariables in whole type header"
  return type
end P043LocalCapsWholeConstantType

namespace P043LocalCapsOriginalAddFromSupplier
open Lean Meta Elab Term in
/-- Preserve the exact original Add expression from the original input sum. -/
elab "p043_local_caps_original_add% " supplier:term:max : term => do
  pure ()
  let proof ← instantiateMVars (← elabTerm supplier none)
  if proof.hasMVar then
    if proof.hasLooseBVars then
      throwError "Original addition supplier remains unfixed after instantiateMVars: hasMVar=true, hasLooseBVars=true"
    else
      throwError "Original addition supplier remains unfixed after instantiateMVars: hasMVar=true, hasLooseBVars=false"
  if proof.hasLooseBVars then
    throwError "Original addition supplier remains unfixed after instantiateMVars: hasMVar=false, hasLooseBVars=true"
  let type ← instantiateMVars (← inferType proof)
  pure ()
  if type.hasMVar then
    if type.hasLooseBVars then
      throwError "Original addition supplier type remains unfixed after instantiateMVars: hasMVar=true, hasLooseBVars=true"
    else
      throwError "Original addition supplier type remains unfixed after instantiateMVars: hasMVar=true, hasLooseBVars=false"
  if type.hasLooseBVars then
    throwError "Original addition supplier type remains unfixed after instantiateMVars: hasMVar=false, hasLooseBVars=true"
  pure ()
  -- The fixed original suppliers have exactly four literal forall binders.
  -- Inspect their body without introducing local variables or reducing types.
  let mut body := type
  for _ in [:4] do
    match body.consumeMData with
    | .forallE _ _ rest _ => body := rest
    | _ => throwError "Original addition supplier must retain exactly s, t, index, point as literal forall binders"
  pure ()
  do
    let equation := body.consumeMData
    let eqArgs := equation.getAppArgs
    unless equation.getAppFn.isConstOf ``Eq && eqArgs.size == 3 do
      throwError "Original addition supplier must conclude its literal equality"
    let lhs := eqArgs[1]!.consumeMData
    let lhsArgs := lhs.getAppArgs
    let mut frame : Array Expr := #[]
    let mut expectedInputIndex : Nat := 0
    if lhs.getAppFn.isConstOf
        ``KnotHolonomy.ContractRevision20261117.SourceForward0306.P037OriginalSourceSections.SourceSectionShape.one then
      unless lhsArgs.size == 9 do
        throwError "Unexpected original outgoing one-field application shape"
      let source := lhsArgs[6]!.consumeMData
      unless source.getAppFn.isConstOf
          ``KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationOutgoingPhysicalSource.sourceSection &&
          source.getAppArgs.size == 14 do
        throwError "Unexpected original outgoing source-section application shape"
      frame := source.getAppArgs
      expectedInputIndex := 13
    else if lhs.getAppFn.isConstOf
        ``KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationIncomingCapSource.one then
      unless lhsArgs.size == 12 do
        throwError "Unexpected original incoming one-field application shape"
      frame := lhsArgs
      expectedInputIndex := 9
    else
      throwError "Original addition supplier left side is not a preserved cap read"
    let isOriginalInputSum (expression : Expr) : Bool :=
      let application := expression.consumeMData
      let args := application.getAppArgs
      application.getAppFn.isConstOf ``HAdd.hAdd && args.size == 6 &&
        args[4]! == Lean.Expr.bvar 3 && args[5]! == Lean.Expr.bvar 2
    unless isOriginalInputSum frame[expectedInputIndex]! do
      throwError "Original source input is not the exact s + t application"
    let candidates := frame.filter isOriginalInputSum
    if candidates.isEmpty then
      throwError "Original input addition dictionary was not found"
    let mut selected : Option Expr := none
    for candidate in candidates do
      let args := candidate.consumeMData.getAppArgs
      unless args[0]! == args[1]! && args[1]! == args[2]! do
        throwError "Original input addition must retain the same three carrier expressions"
      let wrapper := args[3]!.consumeMData
      let wrapperArgs := wrapper.getAppArgs
      unless wrapper.getAppFn.isConstOf ``instHAdd && wrapperArgs.size == 2 do
        throwError "Original input addition must retain its exact instHAdd wrapper"
      unless wrapperArgs[0]! == args[0]! do
        throwError "Original HAdd wrapper changed the input carrier expression"
      -- Return this exact subexpression; do not synthesize or rebuild an instance.
      let originalAdd := wrapperArgs[1]!
      let originalShape := originalAdd.consumeMData
      unless originalShape.getAppFn.isConstOf ``Submodule.add &&
          originalShape.getAppArgs.size == 6 do
        throwError "Original input Add dictionary must retain its original submodule application"
      if originalAdd.hasMVar || originalAdd.hasLooseBVars then
        throwError "Original Add expression contains unresolved or loose variables"
      -- No telescope fvars were introduced. The same hasLooseBVars guard
      -- above rejects dependence on any of the four uninstantiated binders,
      -- including occurrences underneath internal lambdas or foralls.
      if let some previous := selected then
        unless originalAdd == previous do
          throwError "Original input Add candidates are not raw-equal"
      else
        selected := some originalAdd
    match selected with
    | some originalAdd => do
      pure ()
      return originalAdd
    | none => throwError "Original input Add expression was not selected"
end P043LocalCapsOriginalAddFromSupplier


namespace P043SourceScalarSelectedNormalizationV019

private def mark (stage : String) (extra : List (String × Lean.Json) := []) : IO Unit := do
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

-- One structural pass only visits original children. New beta/zeta/projection
-- results are revisited by the explicitly bounded outer fixed-point loop.
-- The only fvars replaced are the two actual original local let declarations.
private def structuralPass (locals : Array (Lean.FVarId × Lean.Expr))
    (shapeName ctorName : Lean.Name) (exprNode : Lean.Expr)
    (memo : Lean.ExprStructMap Lean.Expr) :
    Lean.Expr × Lean.ExprStructMap Lean.Expr × Nat :=
  if let some old := memo[Lean.ExprStructEq.mk exprNode]? then
    (old, memo, 0)
  else
    let (result, memo, count) : Lean.Expr × Lean.ExprStructMap Lean.Expr × Nat := match exprNode with
      | .fvar id =>
        if let some (_, value) := locals.find? (fun row => row.1 == id) then
          (value, memo, 1)
        else (exprNode, memo, 0)
      | .mdata data body =>
        let (body, memo, count) := structuralPass locals shapeName ctorName body memo
        (Lean.Expr.mdata data body, memo, count)
      | .app fn arg =>
        let (fn, memo, fnCount) := structuralPass locals shapeName ctorName fn memo
        let (arg, memo, argCount) := structuralPass locals shapeName ctorName arg memo
        if let .lam _ _ body _ := fn.consumeMData then
          (body.instantiate1 arg, memo, fnCount + argCount + 1)
        else (Lean.Expr.app fn arg, memo, fnCount + argCount)
      | .lam name type body bi =>
        let (type, memo, typeCount) := structuralPass locals shapeName ctorName type memo
        let (body, memo, bodyCount) := structuralPass locals shapeName ctorName body memo
        if let .app fn arg := body.consumeMData then
          if arg.consumeMData == Lean.Expr.bvar 0 && !(fn.hasLooseBVar 0) then
            -- The erased argument does not occur in fn; instantiate1 only
            -- lowers its other free de Bruijn indices and inserts no value.
            (fn.instantiate1 (Lean.Expr.sort Lean.Level.zero), memo, typeCount + bodyCount + 1)
          else (Lean.Expr.lam name type body bi, memo, typeCount + bodyCount)
        else (Lean.Expr.lam name type body bi, memo, typeCount + bodyCount)
      | .forallE name type body bi =>
        let (type, memo, typeCount) := structuralPass locals shapeName ctorName type memo
        let (body, memo, bodyCount) := structuralPass locals shapeName ctorName body memo
        (Lean.Expr.forallE name type body bi, memo, typeCount + bodyCount)
      | .letE _ _ value body _ =>
        let (value, memo, valueCount) := structuralPass locals shapeName ctorName value memo
        let (body, memo, bodyCount) := structuralPass locals shapeName ctorName body memo
        (body.instantiate1 value, memo, valueCount + bodyCount + 1)
      | .proj name idx body =>
        let (body, memo, count) := structuralPass locals shapeName ctorName body memo
        let bodyCore := body.consumeMData
        let arguments := bodyCore.getAppArgs
        if name == shapeName && idx == 1 && bodyCore.getAppFn.isConstOf ctorName && arguments.size == 12 then
          -- Runtime constructor guards below require the original six
          -- parameters and six fields. Field one is argument 6 + 1.
          (arguments[7]!, memo, count + 1)
        else (Lean.Expr.proj name idx body, memo, count)
      | _ => (exprNode, memo, 0)
    (result, memo.insert (Lean.ExprStructEq.mk exprNode) result, count)
termination_by structural exprNode

private def guardPointwiseEq (exprNode : Lean.Expr) : Lean.Elab.Tactic.TacticM Unit := do
  unless exprNode.consumeMData.getAppFn.isConstOf ``Eq && exprNode.consumeMData.getAppArgs.size == 3 do
    throwError "P043 scalar normalization requires the complete original pointwise Eq"
  if exprNode.hasMVar || exprNode.hasLevelMVar || exprNode.hasLooseBVars then
    throwError "P043 scalar normalization requires instantiated original expressions in the unchanged local context"

-- This uses the fixed standard delta tactic's intermediate change APIs with
-- checkDefEq=false, after only these exact original values and structural
-- reductions. It deliberately does not repeat an elaborator isDefEq check.
-- Ordinary exact and the unchanged strict kernel remain mandatory gates.
def normalize (supplierName : Lean.Name) (names : Array Lean.Name) :
    Lean.Elab.Tactic.TacticM Unit := Lean.Elab.Tactic.withMainContext do
  mark "ENTERED"
  let expected : Array String := #[
    "KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationCompactCaps.source",
    "KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationCompactCaps.CapPair",
    "KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationCompactCaps.p043OriginalCapPairSMul",
    "KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationCompactCaps.CapPair._proof_1",
    "KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationCompactCaps.CapPair._proof_2",
    "KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationCompactCaps.CapPair._proof_3",
    "KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationCompactCaps.CapPair._proof_4",
    "KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationCompactCaps.CapPair._proof_5",
    "KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationCompactCaps.CapPair._proof_6",
    "KnotHolonomy.ContractRevision20261117.SourceForward0306.P037OriginalSourceSections.SourceSection._proof_1",
    "KnotHolonomy.ContractRevision20261117.SourceForward0306.P037OriginalSourceSections.SourceSection._proof_2",
    "KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationCapSources.union",
    "KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationIncomingCapSource.sourceSection",
    "KnotHolonomy.ContractRevision20261117.SourceForward0306.P037OriginalSourceSections.SourceSectionShape.one",
    "KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationCompactCaps.p043OriginalCapPairSMul._proof_1",
    "KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationCompactCaps.p043OriginalCapPairSMul._proof_2",
    "KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationCompactCaps.p043OriginalCapPairSMul._proof_3",
    "KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationCompactCaps.p043OriginalCapPairSMul._proof_4"]
  unless names.size == 18 do
    throwError "P043 scalar normalization requires exactly eighteen actually captured original names"
  let mut declarationRows : Array Lean.Json := #[]
  for idx in [:names.size] do
    unless names[idx]!.toString == expected[idx]! do
      throwError "P043 scalar normalization changed an original declaration name or order"
    let info ← Lean.getConstInfo names[idx]!
    let isDefinition := idx < 3 || (idx >= 11 && idx <= 13)
    let (kind, value) ← match info with
      | .defnInfo data =>
        if isDefinition then pure ("definition", data.value)
        else throwError "P043 scalar proof wrapper must remain an ordinary theorem"
      | .thmInfo data =>
        if !isDefinition then pure ("theorem", data.value)
        else throwError "P043 scalar selected definition changed its declaration kind"
      | _ => throwError "P043 scalar normalization does not select axioms or opaque computational declarations"
    let expectedLevels : List String :=
      if idx < 3 || idx == 11 || idx == 12 then ["u"]
      else if idx == 9 || idx == 10 then []
      else if idx == 13 then ["u_1", "u_2", "u_3"]
      else ["u_1"]
    unless info.levelParams.map Lean.Name.toString == expectedLevels do
      throwError "P043 scalar normalization changed original universe parameters"
    if info.type.hasMVar || info.type.hasLevelMVar || value.hasMVar || value.hasLevelMVar ||
        info.type.hasLooseBVars || value.hasLooseBVars then
      throwError "P043 scalar selected declaration is not closed over its original binders"
    declarationRows := declarationRows.push (Lean.Json.mkObj [
      ("name", Lean.toJson info.name.toString), ("kind", Lean.toJson kind),
      ("level_params", Lean.toJson (info.levelParams.map Lean.Name.toString)),
      ("type_expr_hash", Lean.toJson (toString info.type.hash)),
      ("value_expr_hash", Lean.toJson (toString value.hash))])
  let shapeName := ``KnotHolonomy.ContractRevision20261117.SourceForward0306.P037OriginalSourceSections.SourceSectionShape
  let ctorName := ``KnotHolonomy.ContractRevision20261117.SourceForward0306.P037OriginalSourceSections.SourceSectionShape.mk
  let ctor ← Lean.getConstInfo ctorName
  match ctor with
  | .ctorInfo data =>
    unless data.name == ctorName && data.induct == shapeName && data.cidx == 0 &&
        data.numParams == 6 && data.numFields == 6 do
      throwError "P043 scalar projection changed the original six-parameter/six-field constructor"
  | _ => throwError "P043 scalar projection requires the original constructor"
  let goal ← Lean.Elab.Tactic.getMainGoal
  let supplier ← Lean.Meta.getLocalDeclFromUserName supplierName
  let goalRaw ← goal.getType
  let supplierRaw := supplier.type
  mark "RAW_TYPES_READ" [
    ("goal_raw_has_mvar", Lean.toJson goalRaw.hasMVar),
    ("supplier_raw_has_mvar", Lean.toJson supplierRaw.hasMVar)]
  let goalBefore ← Lean.instantiateMVars goalRaw
  let supplierBefore ← Lean.instantiateMVars supplierRaw
  guardPointwiseEq goalBefore
  guardPointwiseEq supplierBefore
  mark "INSTANTIATED_ORIGINAL_TYPES_GUARDED" [
    ("selected_declarations", Lean.Json.arr declarationRows),
    ("option_maxHeartbeats", Lean.toJson (Lean.maxHeartbeats.get (← Lean.getOptions))),
    ("core_maxHeartbeats", Lean.toJson (← readThe Lean.Core.Context).maxHeartbeats),
    ("goal_type_expr_hash", Lean.toJson (toString goalBefore.hash)),
    ("supplier_type_expr_hash", Lean.toJson (toString supplierBefore.hash)),
    ("selected_definition_count", Lean.toJson (6 : Nat)),
    ("selected_ordinary_theorem_count", Lean.toJson (12 : Nat)),
    ("allowOpaque_for_selected_original_values_only", Lean.toJson true),
    ("intermediate_change_checkDefEq", Lean.toJson false),
    ("ordinary_exact_and_strict_kernel_still_required", Lean.toJson true)]
  let selected := fun name => names.contains name
  mark "SUPPLIER_DELTA_ENTERED"
  let supplierDelta ← Lean.Meta.deltaExpand supplierBefore selected true
  mark "SUPPLIER_DELTA_RETURNED" [
    ("supplier_type_expr_hash", Lean.toJson (toString supplierDelta.hash))]
  mark "GOAL_DELTA_ENTERED"
  let goalDelta ← Lean.Meta.deltaExpand goalBefore selected true
  mark "GOAL_DELTA_RETURNED" [
    ("goal_type_expr_hash", Lean.toJson (toString goalDelta.hash))]
  let mut locals : Array (Lean.FVarId × Lean.Expr) := #[]
  for localName in #[`outOne, `inOne] do
    let localDecl ← Lean.Meta.getLocalDeclFromUserName localName
    let some originalValue := localDecl.value? true
      | throwError "P043 scalar normalization requires the original outOne/inOne local let values"
    let originalValue ← Lean.instantiateMVars originalValue
    if originalValue.hasMVar || originalValue.hasLevelMVar || originalValue.hasLooseBVars then
      throwError "P043 scalar original local let value is unresolved"
    mark ("ORIGINAL_LOCAL_" ++ localName.toString ++ "_DELTA_ENTERED") [
      ("fvar_id", Lean.toJson localDecl.fvarId.name.toString),
      ("original_value_expr_hash", Lean.toJson (toString originalValue.hash))]
    let value ← Lean.Meta.deltaExpand originalValue selected true
    locals := locals.push (localDecl.fvarId, value)
    mark ("ORIGINAL_LOCAL_" ++ localName.toString ++ "_DELTA_RETURNED") [
      ("value_expr_hash", Lean.toJson (toString value.hash))]
  unless locals.size == 2 && locals[0]!.1 != locals[1]!.1 do
    throwError "P043 scalar normalization changed the two distinct original local lets"
  let mut supplierNormalized := supplierDelta
  let mut goalNormalized := goalDelta
  let mut converged := false
  for step in [:32] do
    mark ("STRUCTURAL_PASS_" ++ toString step ++ "_ENTERED")
    let (supplierNext, memo, supplierCount) := structuralPass locals shapeName ctorName supplierNormalized {}
    let (goalNext, _, goalCount) := structuralPass locals shapeName ctorName goalNormalized memo
    let unchanged := Lean.Expr.equal supplierNormalized supplierNext && Lean.Expr.equal goalNormalized goalNext
    supplierNormalized := supplierNext
    goalNormalized := goalNext
    mark ("STRUCTURAL_PASS_" ++ toString step ++ "_RETURNED") [
      ("unchanged", Lean.toJson unchanged),
      ("unique_rewrite_events_in_this_shared_memo_pass", Lean.toJson (supplierCount + goalCount)),
      ("supplier_expr_hash", Lean.toJson (toString supplierNext.hash)),
      ("goal_expr_hash", Lean.toJson (toString goalNext.hash))]
    if unchanged then
      converged := true
      break
  unless converged do
    throwError "P043 scalar selected structural reductions did not reach the bounded fixed point"
  guardPointwiseEq supplierNormalized
  guardPointwiseEq goalNormalized
  mark "STANDARD_LOCAL_CHANGE_ENTERED"
  let next ← goal.changeLocalDecl supplier.fvarId supplierNormalized false
  mark "STANDARD_LOCAL_CHANGE_RETURNED"
  mark "STANDARD_GOAL_CHANGE_ENTERED"
  let next ← next.change goalNormalized false
  Lean.Elab.Tactic.replaceMainGoal [next]
  mark "STANDARD_GOAL_CHANGE_RETURNED"

def checkCanonicalTypes (supplierName : Lean.Name) :
    Lean.Elab.Tactic.TacticM Unit := Lean.Elab.Tactic.withMainContext do
  mark "CANONICAL_CHECK_ENTERED"
  let goalRaw ← Lean.Elab.Tactic.getMainTarget
  let supplier ← Lean.Meta.getLocalDeclFromUserName supplierName
  let goalType ← Lean.instantiateMVars goalRaw
  let supplierType ← Lean.instantiateMVars supplier.type
  guardPointwiseEq goalType
  guardPointwiseEq supplierType
  mark "CANONICAL_TYPES_INSTANTIATED"
  let (goalCanonical, memo) := canonical goalType {}
  mark "GOAL_CANONICAL_RETURNED"
  let (supplierCanonical, _) := canonical supplierType memo
  mark "SUPPLIER_CANONICAL_RETURNED"
  let equal := Lean.Expr.equal goalCanonical supplierCanonical
  mark "ACTUAL_COMPLETE_POINTWISE_EQ_COMPARISON" [
    ("canonical_structural_equal", Lean.toJson equal),
    ("goal_type_expr_hash", Lean.toJson (toString goalType.hash)),
    ("supplier_type_expr_hash", Lean.toJson (toString supplierType.hash)),
    ("quotient", Lean.toJson "Erase only metadata and binder names; retain all structured names, levels, binder infos and expression children"),
    ("formal_pass", Lean.toJson false)]
  unless equal do
    throwError "P043 scalar selected normalization did not align the two complete original Eq types"

def phase (stage : String) : Lean.Elab.Tactic.TacticM Unit := mark stage

end P043SourceScalarSelectedNormalizationV019

namespace P043LocalCapsOriginalSmulFromSupplierV015
open Lean Meta Elab Term in
/-- Preserve the exact original SMul expression from the original input scalar product. -/
elab "p043_local_caps_original_smul% " supplier:term:max : term => do
  pure ()
  let proof ← instantiateMVars (← elabTerm supplier none)
  if proof.hasMVar then
    if proof.hasLooseBVars then
      throwError "Original scalar multiplication supplier remains unfixed after instantiateMVars: hasMVar=true, hasLooseBVars=true"
    else
      throwError "Original scalar multiplication supplier remains unfixed after instantiateMVars: hasMVar=true, hasLooseBVars=false"
  if proof.hasLooseBVars then
    throwError "Original scalar multiplication supplier remains unfixed after instantiateMVars: hasMVar=false, hasLooseBVars=true"
  let .const supplierName supplierLevels := proof.consumeMData.getAppFn.consumeMData
    | throwError "Original scalar supplier must be a fixed original constant application"
  let supplierArguments := proof.consumeMData.getAppArgs
  let isIncoming := supplierName ==
    ``KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationCapSourceLinearity.incoming_smul
  let isOutgoing := supplierName ==
    ``KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationCapSourceLinearity.outgoing_smul
  unless (isIncoming && supplierArguments.size == 9) ||
      (isOutgoing && supplierArguments.size == 13) do
    throwError "Original scalar supplier name or exact prefix arity changed"
  let supplierInfo ← getConstInfo supplierName
  let .thmInfo _ := supplierInfo
    | throwError "Original scalar supplier is not its qualified ordinary theorem"
  unless supplierInfo.levelParams == [`u] && supplierLevels.length == 1 do
    throwError "Original scalar supplier universe parameters changed"
  if proof.hasLevelMVar then
    throwError "Original scalar supplier contains unresolved universe metavariables"
  let .fvar originalNeZero := supplierArguments[3]!
    | throwError "Original scalar supplier lost the existing NeZero n instance"
  let context ← getLCtx
  let some instanceDeclaration := context.find? originalNeZero
    | throwError "Original scalar supplier NeZero instance is not in the local context"
  unless instanceDeclaration.binderInfo == .instImplicit do
    throwError "Original scalar supplier changed the original instance binder kind"
  let instanceType ← instantiateMVars instanceDeclaration.type
  unless instanceType.consumeMData.getAppFn.isConstOf ``NeZero &&
      instanceType.consumeMData.getAppArgs.size == 3 &&
      instanceType.consumeMData.getAppArgs.back! == supplierArguments[2]! do
    throwError "Original scalar supplier changed the NeZero n input"
  let type ← instantiateMVars (← inferType proof)
  pure ()
  if type.hasMVar then
    if type.hasLooseBVars then
      throwError "Original scalar multiplication supplier type remains unfixed after instantiateMVars: hasMVar=true, hasLooseBVars=true"
    else
      throwError "Original scalar multiplication supplier type remains unfixed after instantiateMVars: hasMVar=true, hasLooseBVars=false"
  if type.hasLooseBVars then
    throwError "Original scalar multiplication supplier type remains unfixed after instantiateMVars: hasMVar=false, hasLooseBVars=true"
  pure ()
  -- The fixed original suppliers have exactly four literal forall binders.
  -- Inspect their body without introducing local variables or reducing types.
  let mut body := type
  for _ in [:4] do
    match body.consumeMData with
    | .forallE _ _ rest _ => body := rest
    | _ => throwError "Original scalar multiplication supplier must retain exactly c, s, index, point as literal forall binders"
  pure ()
  do
    let equation := body.consumeMData
    let eqArgs := equation.getAppArgs
    unless equation.getAppFn.isConstOf ``Eq && eqArgs.size == 3 do
      throwError "Original scalar multiplication supplier must conclude its literal equality"
    let lhs := eqArgs[1]!.consumeMData
    let lhsArgs := lhs.getAppArgs
    let mut frame : Array Expr := #[]
    let mut expectedInputIndex : Nat := 0
    if lhs.getAppFn.isConstOf
        ``KnotHolonomy.ContractRevision20261117.SourceForward0306.P037OriginalSourceSections.SourceSectionShape.one then
      unless lhsArgs.size == 9 do
        throwError "Unexpected original outgoing one-field application shape"
      let source := lhsArgs[6]!.consumeMData
      unless source.getAppFn.isConstOf
          ``KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationOutgoingPhysicalSource.sourceSection &&
          source.getAppArgs.size == 14 do
        throwError "Unexpected original outgoing source-section application shape"
      frame := source.getAppArgs
      expectedInputIndex := 13
    else if lhs.getAppFn.isConstOf
        ``KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationIncomingCapSource.one then
      unless lhsArgs.size == 12 do
        throwError "Unexpected original incoming one-field application shape"
      frame := lhsArgs
      expectedInputIndex := 9
    else
      throwError "Original scalar multiplication supplier left side is not a preserved cap read"
    let isOriginalInputScalarProduct (expression : Expr) : Bool :=
      let application := expression.consumeMData
      let args := application.getAppArgs
      application.getAppFn.isConstOf ``HSMul.hSMul && args.size == 6 &&
        args[4]! == Lean.Expr.bvar 3 && args[5]! == Lean.Expr.bvar 2
    unless isOriginalInputScalarProduct frame[expectedInputIndex]! do
      throwError "Original source input is not the exact c • s application"
    let candidates := frame.filter isOriginalInputScalarProduct
    if candidates.isEmpty then
      throwError "Original input scalar multiplication dictionary was not found"
    let mut selected : Option Expr := none
    for candidate in candidates do
      let args := candidate.consumeMData.getAppArgs
      unless args[0]!.consumeMData.isConstOf ``Real && args[1]! == args[2]! do
        throwError "Original input scalar multiplication must retain Real and the same input/output carrier"
      let wrapper := args[3]!.consumeMData
      let wrapperArgs := wrapper.getAppArgs
      unless wrapper.getAppFn.isConstOf ``instHSMul && wrapperArgs.size == 3 do
        throwError "Original input scalar multiplication must retain its exact instHSMul wrapper"
      unless wrapperArgs[0]! == args[0]! && wrapperArgs[1]! == args[1]! do
        throwError "Original HSMul wrapper changed the scalar or input carrier expression"
      -- Return this exact subexpression; do not synthesize or rebuild an instance.
      let originalSmul := wrapperArgs[2]!
      let originalShape := originalSmul.consumeMData
      unless originalShape.getAppFn.isConstOf ``Submodule.smul &&
          originalShape.getAppArgs.size == 10 do
        throwError "Original input Add dictionary must retain its original submodule application"
      if originalSmul.hasMVar || originalSmul.hasLevelMVar || originalSmul.hasLooseBVars then
        throwError "Original SMul expression contains unresolved or loose variables"
      -- No telescope fvars were introduced. The same hasLooseBVars guard
      -- above rejects dependence on any of the four uninstantiated binders,
      -- including occurrences underneath internal lambdas or foralls.
      if let some previous := selected then
        unless originalSmul == previous do
          throwError "Original input Add candidates are not raw-equal"
      else
        selected := some originalSmul
    match selected with
    | some originalSmul => do
      pure ()
      pure ()
      return originalSmul
    | none => throwError "Original input Add expression was not selected"
end P043LocalCapsOriginalSmulFromSupplierV015


namespace P043LocalCapsOriginalProductExpr
open Lean Meta Elab Term

p043_local_caps_observe "original_twenty_builder_definition"
/-- Construct the same fully applied qualified theorem from the original twenty
terms. This builder is not a proof checker: ordinary declaration/kernel checking,
the complete original literal and downstream actual calls remain mandatory. -/
elab "p043_local_caps_original_product%" "[" inputs:term,* "]" : term => do
  let recordPhase (label : String) (withHeartbeats : Bool) : TermElabM Unit := do
    pure ()
  recordPhase "ENTRY" true
  let terms := inputs.getElems
  unless terms.size == 20 do
    throwError "Original product application requires exactly twenty terms"
  let mut arguments : Array Expr := #[]
  let mut originalNominalCarriers : Array Expr := #[]
  for position in [:terms.size] do
    recordPhase ("INPUT_" ++ toString position ++ "_BEFORE") false
    let syntaxTerm := terms[position]!
    let expression ← elabTerm syntaxTerm none
    synthesizeSyntheticMVarsNoPostponing
    let expression ← instantiateMVars expression
    if expression.hasMVar || expression.hasLooseBVars then
      throwError "Original product argument has unresolved or loose variables"
    -- Preserve the original nominal Submodule value for its exact spine guard.
    -- The helper expects A/B : Type, so use the ordinary type elaborator on
    -- the same original syntax to restore its original CoeSort insertion.
    if position == 6 || position == 7 then
      originalNominalCarriers := originalNominalCarriers.push expression
    let expression ← if position == 6 || position == 7 then do
        let carrier ← Lean.Elab.Term.elabType syntaxTerm
        synthesizeSyntheticMVarsNoPostponing
        let carrier ← instantiateMVars carrier
        if carrier.hasMVar || carrier.hasLooseBVars then
          throwError "Original coerced product carrier has unresolved or loose variables"
        pure carrier
      else pure expression
    arguments := arguments.push expression
    recordPhase ("INPUT_" ++ toString position ++ "_AFTER") false
  recordPhase "ORIGINAL_ARGUMENTS_ELABORATED" false
  unless originalNominalCarriers.size == 2 do
    throwError "Original nominal carrier pair was not preserved"

  let originalLocal (name : Name) : TermElabM Expr := do
    return mkFVar (← getLocalDeclFromUserName name).fvarId
  for (position, name) in
      [(0, `x), (1, `d), (2, `n), (3, `S), (4, `hn),
       (14, `hOut), (15, `hIn), (16, `a), (17, `b), (18, `i), (19, `z)] do
    unless arguments[position]!.consumeMData == (← originalLocal name) do
      throwError "Original product argument changed its original local variable"
  let hS ← originalLocal `hS
  let hAb ← originalLocal `hAb
  let anchor ← originalLocal `anchor
  let w ← originalLocal `w
  let pos ← originalLocal `pos
  let hR ← originalLocal `hR
  let D26 ← originalLocal `D26

  let setupType ← instantiateMVars (← inferType arguments[3]!)
  if setupType.hasMVar || setupType.hasLooseBVars then
    throwError "Original setup type or universe remains unfixed"
  let .const setupName setupLevels := setupType.consumeMData.getAppFn
    | throwError "Original setup type is not the original named ASDSetup.Raw"
  unless setupName == ``KnotHolonomy.FullContracts20261013.ASDSetup.Raw &&
      setupType.consumeMData.getAppArgs.size == 4 && setupLevels.length == 1 do
    throwError "Original setup universe or Raw application shape changed"
  let setupLevel := setupLevels.head!
  -- The two Type universes are derived from their actual sorts, never guessed.
  let carrierUniverse (carrier : Expr) : TermElabM Level := do
    let actualType ← instantiateMVars (← inferType carrier)
    if actualType.hasMVar || actualType.hasLooseBVars then
      throwError "Original product carrier sort is not fixed"
    let .sort (.succ actualLevel) := actualType.consumeMData
      | throwError "Original product carrier must have an actual successor sort"
    return actualLevel
  let incomingLevel ← carrierUniverse arguments[6]!
  let outgoingLevel ← carrierUniverse arguments[7]!
  let levels := [setupLevel, incomingLevel, outgoingLevel]

  let outgoingName :=
    ``KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationOutgoingPhysicalSource.sourceSection
  let incomingName :=
    ``KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationIncomingCapSource.sourceSection
  let outgoingApplication := arguments[11]!.consumeMData
  let outgoingArguments := outgoingApplication.getAppArgs
  unless outgoingApplication.getAppFn == Lean.mkConst outgoingName [setupLevel] &&
      outgoingArguments.size == 13 do
    throwError "Original outgoing source function or universe changed"
  let originalNeZero := outgoingArguments[3]!.consumeMData
  let .fvar instanceId := originalNeZero
    | throwError "Original NeZero n must remain its existing local instance"
  let localContext ← Lean.MonadLCtx.getLCtx
  let some instanceDeclaration := localContext.find? instanceId
    | throwError "Original NeZero n instance is absent from the local context"
  unless instanceDeclaration.binderInfo == .instImplicit do
    throwError "Original NeZero n is no longer the instance binder"
  let instanceType ← instantiateMVars instanceDeclaration.type
  let instanceArguments := instanceType.consumeMData.getAppArgs
  unless instanceType.consumeMData.getAppFn.isConstOf ``NeZero &&
      instanceArguments.size == 3 && instanceArguments[0]!.consumeMData.isConstOf ``Nat &&
      instanceArguments[2]!.consumeMData == arguments[2]!.consumeMData do
    throwError "Original instance does not retain Nat NeZero with the same n"
  let checkSpine (expression : Expr) (name : Name) (expected : Array Expr) : TermElabM Unit := do
    let view := expression.consumeMData
    unless view.getAppFn == Lean.mkConst name [setupLevel] && view.getAppArgs.size == expected.size do
      throwError "Original named source application changed its head, universe or arity"
    for position in [:expected.size] do
      unless view.getAppArgs[position]!.consumeMData == expected[position]!.consumeMData do
        throwError "Original named source application changed an argument"
  checkSpine arguments[11]! outgoingName
    #[arguments[0]!, arguments[1]!, arguments[2]!, originalNeZero, arguments[3]!,
      hS, hAb, anchor, arguments[4]!, w, D26, pos, hR]
  checkSpine arguments[12]! incomingName
    #[arguments[2]!, originalNeZero, arguments[0]!, arguments[1]!, arguments[3]!,
      hS, hAb, anchor, arguments[4]!, w, pos, hR, D26]
  checkSpine originalNominalCarriers[0]!
    ``KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationIncomingCapSource.CapCore
    #[arguments[2]!, originalNeZero, arguments[0]!, arguments[1]!, arguments[3]!,
      hS, hAb, anchor, D26]
  let outgoingCarrierArguments := originalNominalCarriers[1]!.consumeMData.getAppArgs
  unless outgoingCarrierArguments.size == 12 do
    throwError "Original outgoing quotient carrier arity changed"
  checkSpine originalNominalCarriers[1]!
    ``KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationOutgoingPhysicalSource.QuotientCapCore
    #[arguments[0]!, arguments[1]!, arguments[2]!, originalNeZero, arguments[3]!,
      hS, hAb, anchor, arguments[4]!, w, D26, outgoingCarrierArguments[11]!]
  unless ← isDefEq outgoingCarrierArguments[11]! (mkNatLit 1) do
    throwError "Original outgoing physical carrier rank is not one"
  checkSpine arguments[10]!
    ``KnotHolonomy.ContractRevision20261117.SourceForward0306.P037PairedNative.originalCoefficientFamily
    #[arguments[0]!, arguments[1]!, arguments[2]!, arguments[3]!,
      arguments[4]!, anchor, w, hS, hAb, pos, hR]
  let familyType ← instantiateMVars (← inferType arguments[10]!)
  let familyArguments := familyType.consumeMData.getAppArgs
  unless familyType.consumeMData.getAppFn.isConstOf
      ``KnotHolonomy.ContractRevision20261117.SourceForward0306.P026FullFamilyGroupoid.Family &&
      familyArguments.size == 6 do
    throwError "Original coefficient family type changed"
  for position in [:5] do
    unless familyArguments[position]!.consumeMData == arguments[position]!.consumeMData do
      throwError "Original family geometry or setup changed"
  unless ← isDefEq familyArguments[5]! arguments[5]! do
    throwError "Original family beta changed"

  -- Both input syntax terms retain their original ordinary `show Add ...`.
  -- Normal elaboration of those unchanged terms already checks each original
  -- nominal carrier. Inspect the class here, without duplicating that isDefEq
  -- check or assuming raw equality with an underlying subtype carrier.
  for dictionaryPosition in [8, 9] do
    let dictionary := arguments[dictionaryPosition]!
    let dictionaryType ← instantiateMVars (← inferType dictionary)
    if dictionaryType.hasMVar || dictionaryType.hasLooseBVars then
      throwError "Original Add dictionary type is not fixed"
    unless dictionaryType.consumeMData.getAppFn.isConstOf ``Add &&
        dictionaryType.consumeMData.getAppArgs.size == 1 do
      throwError "Original dictionary is not an Add instance"
  -- The original operation lambda is elaborated normally above. Never replace
  -- its dictionary with one read from an unrelated output-law expression.
  let operation := arguments[13]!.consumeMData
  let .lam _ firstCarrier secondLambda _ := operation
    | throwError "Original output operation is not its two-argument lambda"
  let .lam _ secondCarrier operationBody _ := secondLambda.consumeMData
    | throwError "Original output operation lost its second lambda"
  let operationArguments := operationBody.consumeMData.getAppArgs
  unless operationBody.consumeMData.getAppFn.isConstOf ``HAdd.hAdd &&
      operationArguments.size == 6 && operationArguments[4]! == Expr.bvar 1 &&
      operationArguments[5]! == Expr.bvar 0 do
    throwError "Original output operation is not the original v1 + v2"
  for carrier in #[firstCarrier, secondCarrier,
      operationArguments[0]!, operationArguments[1]!, operationArguments[2]!] do
    if carrier.hasLooseBVars || carrier.hasMVar then
      throwError "Original output operation carrier is not fixed independently of its lambda inputs"
    unless ← isDefEq carrier firstCarrier do
      throwError "Original output operation changed its physical carrier"

  let helperName :=
    ``KnotHolonomy.ContractRevision20261117.SourceForward0306.P043CapProductUnionOneOperationTransport.addAt
  let helperInfo ← getConstInfo helperName
  match helperInfo with
  | .thmInfo _ => pure ()
  | _ => throwError "Original product helper is not its ordinary qualified theorem"
  unless helperInfo.levelParams == [`u, `uA, `uB] do
    throwError "Original product helper universe telescope changed"
  let binderNames : Array String :=
    #["x", "d", "n", "S", "hn", "β", "A", "B", "addA", "addB", "D",
      "outgoing", "incoming", "op", "hOutgoing", "hIncoming", "a", "b", "i", "z"]
  let mut helperRest := helperInfo.type
  for position in [:20] do
    let .forallE binder _ body kind := helperRest.consumeMData
      | throwError "Original product helper lost a binder"
    let expectedKind : BinderInfo :=
      if position < 8 then .implicit else if position < 10 then .instImplicit else .default
    unless binder == Name.mkSimple binderNames[position]! && kind == expectedKind do
      throwError "Original product helper changed binder order, name or kind"
    helperRest := body
  unless helperRest.consumeMData.getAppFn.isConstOf ``Eq &&
      helperRest.consumeMData.getAppArgs.size == 3 do
    throwError "Original product helper must have exactly twenty binders and its equality"
  recordPhase "ORIGINAL_TYPES_AND_SPINES_GUARDED" false

  let produced := mkAppN (mkConst helperName levels) arguments
  if produced.hasMVar || produced.hasLooseBVars then
    throwError "Original product application has unresolved or loose variables"
  unless produced.getAppFn == Lean.mkConst helperName levels && produced.getAppArgs == arguments do
    throwError "Original product application changed the exact twenty-argument spine"
  recordPhase "ACTUAL_APPLICATION_CONSTRUCTED" false
  let producedType ← instantiateMVars (← inferType produced)
  if producedType.hasMVar || producedType.hasLooseBVars then
    throwError "Original product application type is not fixed"
  recordPhase "ACTUAL_APPLICATION_TYPE_INFERRED" false
  let equation := producedType.consumeMData
  let equationArguments := equation.getAppArgs
  unless equation.getAppFn.isConstOf ``Eq && equationArguments.size == 3 do
    throwError "Original product result is not its complete equality"

  let checkProjection (projection : Expr) (name : Name) (pair : Expr) : TermElabM Unit := do
    let view := projection.consumeMData
    let actual := view.getAppArgs
    unless view.getAppFn.isConstOf name && actual.size == 3 &&
        actual[0]! == arguments[6]! && actual[1]! == arguments[7]! && actual[2]! == pair do
      throwError "Original union changed a product projection or carrier"
  let checkSectionValue (value function projection : Expr) : TermElabM Unit := do
    unless value.consumeMData == (mkApp function projection).consumeMData do
      throwError "Original union changed a complete source-section application"
  let readUnion (read : Expr) : TermElabM (Array Expr) := do
    let view := read.consumeMData
    let actual := view.getAppArgs
    unless view.getAppFn.isConstOf
        ``KnotHolonomy.ContractRevision20261117.SourceForward0306.P037OriginalSourceSections.SourceSectionShape.one &&
        actual.size == 9 && actual[7]! == arguments[18]! && actual[8]! == arguments[19]! do
      throwError "Original result changed its full one read, index or point"
    let unionValue := actual[6]!.consumeMData
    let unionArguments := unionValue.getAppArgs
    unless unionValue.getAppFn.isConstOf
        ``KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationCapSources.union &&
        unionArguments.size == 9 do
      throwError "Original result did not retain the nominal union"
    for position in [:6] do
      unless unionArguments[position]! == arguments[position]! do
        throwError "Original nominal union changed its geometry or beta"
    unless unionArguments[6]! == arguments[10]! do
      throwError "Original nominal union changed the coefficient family"
    return unionArguments
  let checkUnionAt (read pair : Expr) : TermElabM Unit := do
    let unionArguments ← readUnion read
    let outgoingProjection := unionArguments[7]!.getAppArgs.back!
    let incomingProjection := unionArguments[8]!.getAppArgs.back!
    checkSectionValue unionArguments[7]! arguments[11]! outgoingProjection
    checkSectionValue unionArguments[8]! arguments[12]! incomingProjection
    checkProjection outgoingProjection ``Prod.snd pair
    checkProjection incomingProjection ``Prod.fst pair
  let leftUnion ← readUnion equationArguments[1]!
  let leftOutgoingProjection := leftUnion[7]!.getAppArgs.back!
  let sumArguments := leftOutgoingProjection.getAppArgs
  unless leftOutgoingProjection.getAppFn.isConstOf ``Prod.snd && sumArguments.size == 3 do
    throwError "Original left union lost its outgoing product projection"
  let pairSum := sumArguments[2]!
  let pairSumArguments := pairSum.getAppArgs
  unless pairSum.getAppFn.isConstOf ``HAdd.hAdd && pairSumArguments.size == 6 &&
      pairSumArguments[4]! == arguments[16]! && pairSumArguments[5]! == arguments[17]! do
    throwError "Original product sum changed a or b"
  for position in [:3] do
    let carrier := pairSumArguments[position]!.consumeMData
    unless carrier.getAppFn.isConstOf ``Prod && carrier.getAppArgs == #[arguments[6]!, arguments[7]!] do
      throwError "Original product addition changed its product carrier"
  let wrapper := pairSumArguments[3]!.consumeMData
  unless wrapper.getAppFn.isConstOf ``instHAdd && wrapper.getAppArgs.size == 2 &&
      wrapper.getAppArgs[0]! == pairSumArguments[0]! do
    throwError "Original product addition changed its instHAdd wrapper"
  let productAdd := wrapper.getAppArgs[1]!.consumeMData
  unless productAdd.getAppFn.isConstOf ``Prod.instAdd &&
      productAdd.getAppArgs == #[arguments[6]!, arguments[7]!, arguments[8]!, arguments[9]!] do
    throwError "Original product addition changed the exact original Add dictionaries"
  checkUnionAt equationArguments[1]! pairSum
  let right := equationArguments[2]!.consumeMData
  let actualRightArguments := right.getAppArgs
  unless actualRightArguments.size >= 2 do
    throwError "Original output operation lost its two operands"
  let rightArguments : Array Expr :=
    #[actualRightArguments[actualRightArguments.size - 2]!,
      actualRightArguments[actualRightArguments.size - 1]!]
  -- Preserve the old exact-lambda branch, including its head metadata handling.
  let sameOriginalApplication :=
    right.getAppFn.consumeMData == operation && actualRightArguments.size == 2
  -- Only the original operation is beta-reduced; no dictionary is reconstructed.
  let expectedOriginalBeta :=
    (mkApp2 operation rightArguments[0]! rightArguments[1]!).headBeta.consumeMData
  let sameOriginalBetaApplication := right == expectedOriginalBeta
  pure ()
  unless sameOriginalApplication || sameOriginalBetaApplication do
    throwError "Original equality changed its output operation application"
  checkUnionAt rightArguments[0]! arguments[16]!
  checkUnionAt rightArguments[1]! arguments[17]!
  unless ← isDefEq equationArguments[0]! firstCarrier do
    throwError "Original equality changed its physical one-field carrier"
  recordPhase "ORIGINAL_EQ_NOMINAL_SPINES_GUARDED" false
  return produced

end P043LocalCapsOriginalProductExpr

/-! Original closed Local Parts7–11; mathematical source bytes are preserved. -/
section P043SourceLocalInverseAssemblyPart1
set_option maxErrors 1 -- P043_MINIMAL_INVERSE_INSTRUMENTATION

/-! Original helper P043RotationCompactCapsLinear; exact post-import bytes follow. -/
section SourceAssemblyPart7

/-! Linearity and actual selected-chart reading of the two-cap compact column. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 220000
set_option maxRecDepth 8192
open Set Function
open scoped Topology ContDiff
namespace P043SourceLiteralSelectedDeltaV014

private def mark (stage : String) (extra : List (String × Lean.Json) := []) : IO Unit := do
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

private def forallCount (exprNode : Lean.Expr) : Nat :=
  match exprNode with
  | .mdata _ body => forallCount body
  | .forallE _ _ body _ => 1 + forallCount body
  | _ => 0

-- This uses the same change APIs and checkDefEq=false intermediate conversion
-- choice as the fixed standard delta tactic, after a narrowly guarded expansion
-- of these existing declaration values. Final ordinary exact and strict kernel
-- checking of the unchanged literal theorem remain mandatory.
def normalize (supplierName : Lean.Name) (names : Array Lean.Name) :
    Lean.Elab.Tactic.TacticM Unit := Lean.Elab.Tactic.withMainContext do
  let expected : Array String := #[
    "KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationCompactCaps.source",
    "KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationCompactCaps.CapPair",
    "KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationCompactCaps.CapPair._proof_1",
    "KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationCompactCaps.CapPair._proof_2",
    "KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationCompactCaps.CapPair._proof_3",
    "KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationCompactCaps.CapPair._proof_4",
    "KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationCompactCaps.CapPair._proof_5",
    "KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationCompactCaps.CapPair._proof_6",
    "KnotHolonomy.ContractRevision20261117.SourceForward0306.P037OriginalSourceSections.SourceSection._proof_1",
    "KnotHolonomy.ContractRevision20261117.SourceForward0306.P037OriginalSourceSections.SourceSection._proof_2"]
  unless names.size == 10 do throwError "P043 selected normalization requires exactly ten original names"
  let mut declarationRows : Array Lean.Json := #[]
  for idx in [:names.size] do
    unless names[idx]!.toString == expected[idx]! do
      throwError "P043 selected normalization changed an original declaration name or order"
    let info ← Lean.getConstInfo names[idx]!
    let (kind, value) ← match info with
      | .defnInfo data =>
        if idx < 2 then pure ("definition", data.value)
        else throwError "P043 selected proof wrapper must be an existing theorem"
      | .thmInfo data =>
        if idx >= 2 then pure ("theorem", data.value)
        else throwError "P043 selected source or CapPair must remain a definition"
      | _ => throwError "P043 selected normalization does not allow axioms or opaque computational declarations"
    let expectedLevels : List String := if idx < 2 then ["u"] else if idx < 8 then ["u_1"] else []
    unless info.levelParams.map Lean.Name.toString == expectedLevels do
      throwError "P043 selected normalization changed original universe parameters"
    if info.type.hasMVar || info.type.hasLevelMVar || value.hasMVar || value.hasLevelMVar then
      throwError "P043 selected original declaration contains metavariables"
    declarationRows := declarationRows.push (Lean.Json.mkObj [
      ("name", Lean.toJson info.name.toString), ("kind", Lean.toJson kind),
      ("level_params", Lean.toJson (info.levelParams.map Lean.Name.toString)),
      ("type_expr_hash", Lean.toJson (toString info.type.hash)),
      ("value_expr_hash", Lean.toJson (toString value.hash))])
  let goal ← Lean.Elab.Tactic.getMainGoal
  let supplier ← Lean.Meta.getLocalDeclFromUserName supplierName
  let goalRaw ← goal.getType
  let supplierRaw := supplier.type
  mark "RAW_TYPES_BEFORE_INSTANTIATE" [
    ("goal_raw_forall_count", Lean.toJson (forallCount goalRaw)),
    ("goal_raw_head", Lean.toJson (match goalRaw.getAppFn with
      | .const name _ => "const:" ++ name.toString
      | .forallE _ _ _ _ => "forallE"
      | .mvar _ => "mvar"
      | .mdata _ _ => "mdata"
      | .letE _ _ _ _ _ => "letE"
      | _ => "other")),
    ("supplier_raw_forall_count", Lean.toJson (forallCount supplierRaw)),
    ("supplier_raw_head", Lean.toJson (match supplierRaw.getAppFn with
      | .const name _ => "const:" ++ name.toString
      | .forallE _ _ _ _ => "forallE"
      | .mvar _ => "mvar"
      | .mdata _ _ => "mdata"
      | .letE _ _ _ _ _ => "letE"
      | _ => "other")),
    ("goal_raw_has_mvar", Lean.toJson goalRaw.hasMVar),
    ("supplier_raw_has_mvar", Lean.toJson supplierRaw.hasMVar),
    ("goal_raw_type_expr_hash", Lean.toJson (toString goalRaw.hash)),
    ("supplier_raw_type_expr_hash", Lean.toJson (toString supplierRaw.hash))]
  let goalBefore ← Lean.instantiateMVars goalRaw
  let supplierBefore ← Lean.instantiateMVars supplierRaw
  mark "TYPES_INSTANTIATED_BEFORE_FORALL_GUARD" [
    ("goal_forall_count", Lean.toJson (forallCount goalBefore)),
    ("goal_head", Lean.toJson (match goalBefore.getAppFn with
      | .const name _ => "const:" ++ name.toString
      | .forallE _ _ _ _ => "forallE"
      | .mvar _ => "mvar"
      | .mdata _ _ => "mdata"
      | .letE _ _ _ _ _ => "letE"
      | _ => "other")),
    ("supplier_forall_count", Lean.toJson (forallCount supplierBefore)),
    ("supplier_head", Lean.toJson (match supplierBefore.getAppFn with
      | .const name _ => "const:" ++ name.toString
      | .forallE _ _ _ _ => "forallE"
      | .mvar _ => "mvar"
      | .mdata _ _ => "mdata"
      | .letE _ _ _ _ _ => "letE"
      | _ => "other")),
    ("goal_has_mvar", Lean.toJson goalBefore.hasMVar),
    ("supplier_has_mvar", Lean.toJson supplierBefore.hasMVar)]
  unless forallCount goalBefore == 17 && forallCount supplierBefore == 17 do
    throwError "P043 selected normalization requires both complete original forall17 types"
  if goalBefore.hasMVar || goalBefore.hasLevelMVar || supplierBefore.hasMVar || supplierBefore.hasLevelMVar then
    throwError "P043 selected normalization requires closed original type expressions"
  mark "BEFORE" [
    ("declarations", Lean.Json.arr declarationRows),
    ("goal_type_expr_hash", Lean.toJson (toString goalBefore.hash)),
    ("supplier_type_expr_hash", Lean.toJson (toString supplierBefore.hash)),
    ("option_maxHeartbeats", Lean.toJson (Lean.maxHeartbeats.get (← Lean.getOptions))),
    ("allowOpaque_for_exact_two_definitions_and_eight_theorems_only", Lean.toJson true),
    ("intermediate_change_checkDefEq", Lean.toJson false),
    ("strict_kernel_and_standard_exact_still_required", Lean.toJson true)]
  let selected := fun name => names.contains name
  mark "SUPPLIER_DELTA_ENTERED"
  let supplierAfter ← Lean.Meta.deltaExpand supplierBefore selected true
  mark "SUPPLIER_DELTA_RETURNED" [
    ("supplier_type_expr_hash", Lean.toJson (toString supplierAfter.hash))]
  mark "GOAL_DELTA_ENTERED"
  let goalAfter ← Lean.Meta.deltaExpand goalBefore selected true
  mark "GOAL_DELTA_RETURNED" [
    ("goal_type_expr_hash", Lean.toJson (toString goalAfter.hash))]
  unless forallCount goalAfter == 17 && forallCount supplierAfter == 17 do
    throwError "P043 selected normalization changed the complete original binder count"
  mark "SUPPLIER_ZETA_ENTERED"
  let (supplierNormalized, memo, supplierZetaCount) := zetaOnly supplierAfter {}
  mark "SUPPLIER_ZETA_RETURNED" [
    ("supplier_type_expr_hash", Lean.toJson (toString supplierNormalized.hash)),
    ("unique_letE_substitutions_this_traversal", Lean.toJson supplierZetaCount)]
  mark "GOAL_ZETA_ENTERED"
  let (goalNormalized, _, goalZetaCount) := zetaOnly goalAfter memo
  mark "GOAL_ZETA_RETURNED" [
    ("goal_type_expr_hash", Lean.toJson (toString goalNormalized.hash)),
    ("unique_letE_substitutions_this_traversal", Lean.toJson goalZetaCount),
    ("shared_memo_total_unique_letE_substitutions", Lean.toJson (supplierZetaCount + goalZetaCount)),
    ("no_whnf_no_general_dsimp_no_other_delta", Lean.toJson true)]
  unless forallCount goalNormalized == 17 && forallCount supplierNormalized == 17 do
    throwError "P043 pure zeta changed the complete original binder count"
  if goalNormalized.hasMVar || goalNormalized.hasLevelMVar || supplierNormalized.hasMVar || supplierNormalized.hasLevelMVar then
    throwError "P043 pure zeta introduced metavariables into original types"
  mark "STANDARD_LOCAL_CHANGE_ENTERED"
  let next ← goal.changeLocalDecl supplier.fvarId supplierNormalized false
  mark "STANDARD_LOCAL_CHANGE_RETURNED"
  mark "STANDARD_GOAL_CHANGE_ENTERED"
  let next ← next.change goalNormalized false
  Lean.Elab.Tactic.replaceMainGoal [next]
  mark "STANDARD_GOAL_CHANGE_RETURNED"

def checkCanonicalTypes (supplierName : Lean.Name) :
    Lean.Elab.Tactic.TacticM Unit := Lean.Elab.Tactic.withMainContext do
  mark "CANONICAL_CHECK_ENTERED"
  let goalRaw ← Lean.Elab.Tactic.getMainTarget
  let supplier ← Lean.Meta.getLocalDeclFromUserName supplierName
  mark "CANONICAL_RAW_TYPES_READ"
  let goalType ← Lean.instantiateMVars goalRaw
  let supplierType ← Lean.instantiateMVars supplier.type
  mark "CANONICAL_TYPES_INSTANTIATED"
  unless forallCount goalType == 17 && forallCount supplierType == 17 do
    throwError "P043 canonical guard requires both complete original forall17 types"
  if goalType.hasMVar || goalType.hasLevelMVar || supplierType.hasMVar || supplierType.hasLevelMVar then
    throwError "P043 post-delta-zeta original types still contain metavariables"
  mark "GOAL_CANONICAL_ENTERED"
  let (goalCanonical, memo) := canonical goalType {}
  mark "GOAL_CANONICAL_RETURNED" [
    ("canonical_goal_expr_hash", Lean.toJson (toString goalCanonical.hash))]
  mark "SUPPLIER_CANONICAL_ENTERED"
  let (supplierCanonical, _) := canonical supplierType memo
  mark "SUPPLIER_CANONICAL_RETURNED" [
    ("canonical_supplier_expr_hash", Lean.toJson (toString supplierCanonical.hash))]
  mark "CANONICAL_EQUALITY_ENTERED"
  let equal := Lean.Expr.equal goalCanonical supplierCanonical
  mark "AFTER_DELTA_ZETA_RAW_TYPE_COMPARISON" [
    ("goal_type_expr_hash", Lean.toJson (toString goalType.hash)),
    ("supplier_type_expr_hash", Lean.toJson (toString supplierType.hash)),
    ("quotient", Lean.toJson "Erase only mdata and binder names; all names, levels, binder infos and expression children retained"),
    ("canonical_structural_equal", Lean.toJson equal),
    ("not_kernel_definitional_equality_or_proof_acceptance", Lean.toJson true)]
  unless equal do throwError "P043 selected normalization did not make the two original complete types structurally equal"

def phase (stage : String) : Lean.Elab.Tactic.TacticM Unit := mark stage

end P043SourceLiteralSelectedDeltaV014

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationCompactCaps
open Geometry.GG02 Geometry.GG02.NormalizedFamily809 Geometry.GG26CanonicalFibre GG28Construction
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects ASDAdjoint ASDGeometry ASDCharacteristicNumbers
open KnotHolonomy.FullContracts20261013.ASDNormalConventions
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001 SourceActualIncomingUnknotCollar001
open P037OriginalSourceSections P037PairedNative P037SameWitness
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S) (anchor : Circle) (hn : 0<n)
  (w : Paired x d n S hn anchor) (pos : PositiveNormalConvention S)
  (hR : ReductionEndCondition S.bundle S.normalReduction)
  (D26 : GG26Data x d S hS hAb anchor)
local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
local instance : CompactSpace (ActualTwoCapAttachment x d S.completion) :=
  KnotHolonomy.ContractRevision20261110.SourceActualTwoCapCompact001.actualTwoCapAttachment_compactSpace
    x d S.completion
local notation "D" => P026Original.ofOriginal x d n S hS hAb pos anchor hn w.Q hR
local notation "e" => selectedCoordinates x d n S hS hAb anchor hn w.Q.D7

abbrev CapPair := P043RotationIncomingCapSource.CapCore n x d S hS hAb anchor D26 ×
  P043RotationOutgoingPhysicalSource.QuotientCapCore x d n S hS hAb anchor hn w D26 1

variable (a b : CapPair x d n S hS hAb anchor hn w D26)

p043_local_caps_observe "source_one_add_whole_original_private"
private def p043CompactCapsWholeSourceOneAddProof (i : P043RotationCapSources.Index x d n) (z : E4) := by
  have hOut := P043RotationCapSourceLinearity.outgoing_add
    x d n S hS hAb anchor hn w D26 pos hR
  have hIn := P043RotationCapSourceLinearity.incoming_add
    x d n S hS hAb anchor D26
  have hOriginal := p043_local_caps_original_product% [
    x, d, n, S, hn, w.Q.D7.charts.beta,
    (P043RotationIncomingCapSource.CapCore n x d S hS hAb anchor D26),
    (P043RotationOutgoingPhysicalSource.QuotientCapCore x d n S hS hAb anchor hn w D26 1),
    (show Add (P043RotationIncomingCapSource.CapCore n x d S hS hAb anchor D26) from p043_local_caps_original_add% hIn),
    (show Add (P043RotationOutgoingPhysicalSource.QuotientCapCore x d n S hS hAb anchor hn w D26 1) from p043_local_caps_original_add% hOut),
    (P037PairedNative.originalCoefficientFamily x d n S hn anchor w hS hAb pos hR),
    (P043RotationOutgoingPhysicalSource.sourceSection
      x d n S hS hAb anchor hn w D26 pos hR),
    (P043RotationIncomingCapSource.sourceSection
      n x d S hS hAb anchor hn w pos hR D26),
    (fun (v1 v2 : E4 →L[ℝ] AdjointModel) => v1 + v2),
    hOut, hIn, a, b, i, z]
  exact hOriginal

p043_local_caps_observe "source_one_add_full_command"
theorem source_one_add :
    p043_local_caps_whole_type% (@p043CompactCapsWholeSourceOneAddProof.{u}) :=
  @p043CompactCapsWholeSourceOneAddProof.{u}

p043_local_caps_observe "source_one_add_whole_original_guard"
run_cmd do
  let privateInfo ← Lean.getConstInfo ``p043CompactCapsWholeSourceOneAddProof
  let aliasInfo ← Lean.getConstInfo ``source_one_add
  let aliasValue ← match aliasInfo with
    | .thmInfo info => pure info.value
    | _ => throwError "Original source_one_add must remain an ordinary theorem"
  let normalizeUniverseLevels : Lean.Expr → Lean.Expr :=
    Lean.Expr.replace fun expression => match expression with
      | .sort level =>
        let normalized := level.normalize
        if normalized == level then none else some (.sort normalized)
      | .const name levels =>
        let normalized := levels.map Lean.Level.normalize
        if normalized == levels then none else some (.const name normalized)
      | _ => none
  let normalizedPrivateType := normalizeUniverseLevels privateInfo.type
  let normalizedPublicType := normalizeUniverseLevels aliasInfo.type
  unless normalizedPublicType == normalizedPrivateType do
    throwError "Whole original source_one_add changed the complete type after standard universe normalization"
  unless aliasInfo.levelParams == privateInfo.levelParams do
    throwError "Whole original source_one_add changed universe parameters"
  unless aliasValue.consumeMData == Lean.Expr.const privateInfo.name
      (privateInfo.levelParams.map Lean.Level.param) do
    throwError "Whole original source_one_add is not the exact unapplied private proof constant"
  let expectedNames : Array String :=
    #["x", "d", "n", "", "S", "hS", "hAb", "anchor", "hn", "w", "pos", "hR", "D26", "a", "b", "i", "z"]
  let mut rest := aliasInfo.type
  let mut rows : Array Lean.Json := #[]
  for idx in [:expectedNames.size] do
    let .forallE actual type body bi := rest.consumeMData
      | throwError "Whole original source_one_add has missing original binders"
    if idx == 3 then
      unless bi == Lean.BinderInfo.instImplicit && type.getAppFn.isConstOf ``NeZero &&
          type.getAppArgs.back!.consumeMData == Lean.Expr.bvar 0 do
        throwError "Whole original source_one_add changed the original NeZero n instance binder"
    else
      unless actual == Lean.Name.mkSimple expectedNames[idx]! && bi == Lean.BinderInfo.default do
        throwError "Whole original source_one_add changed explicit binder name, order or kind"
    rows := rows.push (Lean.Json.mkObj [
      ("name", Lean.toJson actual.toString), ("binder_info", Lean.toJson (reprStr bi)),
      ("binder_type_hash", Lean.toJson (toString type.hash))])
    rest := body
  let result := rest.consumeMData
  unless result.getAppFn.isConstOf ``Eq && result.getAppArgs.size == 3 do
    throwError "Whole original source_one_add must have exactly17 binders and the complete equality result"
  pure ()

p043_local_caps_observe "source_one_add_literal_original_api"
private theorem p043CompactCapsSourceOneAddOriginalLiteral :
  ∀ (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S) (anchor : Circle) (hn : 0<n)
  (w : Paired x d n S hn anchor) (pos : PositiveNormalConvention S)
  (hR : ReductionEndCondition S.bundle S.normalReduction)
  (D26 : GG26Data x d S hS hAb anchor)
  (a b : CapPair x d n S hS hAb anchor hn w D26)
  (i : P043RotationCapSources.Index x d n) (z : E4),
    (source x d n S hS hAb anchor hn w pos hR D26 (a+b).1 (a+b).2).one i z=
      (source x d n S hS hAb anchor hn w pos hR D26 a.1 a.2).one i z+
      (source x d n S hS hAb anchor hn w pos hR D26 b.1 b.2).one i z := by
  run_tac P043SourceLiteralSelectedDeltaV014.phase "BODY_ENTERED"
  have p043SameOriginalSupplier := @source_one_add.{u}
  run_tac P043SourceLiteralSelectedDeltaV014.phase "SUPPLIER_BOUND"
  run_tac (P043SourceLiteralSelectedDeltaV014.normalize `p043SameOriginalSupplier #[``source, ``CapPair, Lean.Name.str ``CapPair "_proof_1", Lean.Name.str ``CapPair "_proof_2", Lean.Name.str ``CapPair "_proof_3", Lean.Name.str ``CapPair "_proof_4", Lean.Name.str ``CapPair "_proof_5", Lean.Name.str ``CapPair "_proof_6", ``P037OriginalSourceSections.SourceSection._proof_1, ``P037OriginalSourceSections.SourceSection._proof_2])
  run_tac (P043SourceLiteralSelectedDeltaV014.checkCanonicalTypes `p043SameOriginalSupplier)
  run_tac P043SourceLiteralSelectedDeltaV014.phase "EXACT_ENTERED"
  exact p043SameOriginalSupplier
  run_tac P043SourceLiteralSelectedDeltaV014.phase "EXACT_RETURNED"
#print axioms p043CompactCapsWholeSourceOneAddProof
#print axioms source_one_add

p043_local_caps_observe "original_cap_pair_scalar_instance"
local instance p043OriginalCapPairSMul :
    SMul ℝ (CapPair x d n S hS hAb anchor hn w D26) :=
  @Prod.instSMul ℝ
    (P043RotationIncomingCapSource.CapCore n x d S hS hAb anchor D26)
    (P043RotationOutgoingPhysicalSource.QuotientCapCore x d n S hS hAb anchor hn w D26 1)
    (p043_local_caps_original_smul%
      (P043RotationCapSourceLinearity.incoming_smul x d n S hS hAb anchor D26))
    (p043_local_caps_original_smul%
      (P043RotationCapSourceLinearity.outgoing_smul x d n S hS hAb anchor hn w D26 pos hR))

p043_local_caps_observe "source_one_smul_full_command"
theorem source_one_smul (c : ℝ) (i : P043RotationCapSources.Index x d n) (z : E4) :
    (source x d n S hS hAb anchor hn w pos hR D26 (c•a).1 (c•a).2).one i z=
      c•(source x d n S hS hAb anchor hn w pos hR D26 a.1 a.2).one i z := by
  let outOne : (P043RotationOutgoingPhysicalSource.QuotientCapCore x d n S hS hAb anchor hn w D26 1) → (Geometry.GG02.Outgoing809.actual962FullPiece x d n) → E4 → (E4 →L[ℝ] AdjointModel) :=
    fun so q y =>
      (P043RotationOutgoingPhysicalSource.sourceSection x d n S hS hAb anchor hn w D26 pos hR so).one q y
  let inOne : (P043RotationIncomingCapSource.CapCore n x d S hS hAb anchor D26) → (KnotHolonomy.ContractRevision20261110.SourceActualIncomingUnknotCollar001.incomingCapBall) → E4 → (E4 →L[ℝ] AdjointModel) :=
    fun si q y => P043RotationIncomingCapSource.one n x d S hS hAb anchor D26 si q y
  have hOut := P043RotationCapSourceLinearity.outgoing_smul
    x d n S hS hAb anchor hn w D26 pos hR c
  have hIn := P043RotationCapSourceLinearity.incoming_smul
    x d n S hS hAb anchor D26 c
  have hOriginal := @P043ProductSumElimPointwiseTransport.smulAt
    ℝ
    (P043RotationIncomingCapSource.CapCore n x d S hS hAb anchor D26)
    (P043RotationOutgoingPhysicalSource.QuotientCapCore x d n S hS hAb anchor hn w D26 1)
    (Geometry.GG02.Outgoing809.actual962FullPiece x d n)
    KnotHolonomy.ContractRevision20261110.SourceActualIncomingUnknotCollar001.incomingCapBall
    E4 (E4 →L[ℝ] AdjointModel)
    (p043_local_caps_original_smul%
      (P043RotationCapSourceLinearity.incoming_smul x d n S hS hAb anchor D26))
    (p043_local_caps_original_smul%
      (P043RotationCapSourceLinearity.outgoing_smul x d n S hS hAb anchor hn w D26 pos hR))
    c
    (fun (f : E4 →L[ℝ] AdjointModel) => c • f) outOne inOne hOut hIn a i z
  run_tac (P043SourceScalarSelectedNormalizationV019.normalize `hOriginal #[``source, ``CapPair, ``p043OriginalCapPairSMul, Lean.Name.str ``CapPair "_proof_1", Lean.Name.str ``CapPair "_proof_2", Lean.Name.str ``CapPair "_proof_3", Lean.Name.str ``CapPair "_proof_4", Lean.Name.str ``CapPair "_proof_5", Lean.Name.str ``CapPair "_proof_6", ``P037OriginalSourceSections.SourceSection._proof_1, ``P037OriginalSourceSections.SourceSection._proof_2, ``P043RotationCapSources.union, ``P043RotationIncomingCapSource.sourceSection, ``P037OriginalSourceSections.SourceSectionShape.one, Lean.Name.str ``p043OriginalCapPairSMul "_proof_1", Lean.Name.str ``p043OriginalCapPairSMul "_proof_2", Lean.Name.str ``p043OriginalCapPairSMul "_proof_3", Lean.Name.str ``p043OriginalCapPairSMul "_proof_4"])
  run_tac (P043SourceScalarSelectedNormalizationV019.checkCanonicalTypes `hOriginal)
  run_tac P043SourceScalarSelectedNormalizationV019.phase "ORDINARY_EXACT_ENTERED"
  exact hOriginal


/-- Exact public full-type alias of the independently checked original literal source law. -/
theorem source_one_add_original_literal :
    p043_local_caps_whole_type% (@p043CompactCapsSourceOneAddOriginalLiteral.{u}) :=
  @p043CompactCapsSourceOneAddOriginalLiteral.{u}

/-- Preserve the exact original product scalar dictionary for downstream connectors. -/
def sourceCapPairSMul :
    p043_local_caps_whole_type% (@p043OriginalCapPairSMul.{u}) :=
  @p043OriginalCapPairSMul.{u}

run_cmd do
  let info ← Lean.getConstInfo ``sourceCapPairSMul
  let mut ty := info.type
  let mut rows : Array Lean.Json := #[]
  while let .forallE name domain body bi := ty.consumeMData do
    rows := rows.push (Lean.Json.mkObj [("name", Lean.toJson name.toString),
      ("binder_info", Lean.toJson (reprStr bi)),
      ("domain_hash", Lean.toJson (toString domain.hash))])
    ty := body
  pure ()

#print axioms source_one_smul
#print axioms source_one_add_original_literal

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationCompactCaps
end
end SourceAssemblyPart7
end P043SourceLocalInverseAssemblyPart1
