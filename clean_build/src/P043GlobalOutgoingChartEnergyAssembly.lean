import P043GlobalRemainingGeometryAssembly
import P043InitialFibreInstances
import P043CovariantLocalNaturality
import P043NativeMultiplierEnergy
import P053E29OriginalFlatSignedFoundation
import P043GlobalAddedChartReadback
import P043GlobalAddedScalarBounds
import P043RotationNativeLocalField
import P043GlobalOutgoingChartJetsPrefixAssembly
import P043GlobalOutgoingLocalEnergyPrefixAssembly

set_option linter.unusedSectionVars false


set_option maxErrors 1 -- P043_OUTGOING_CHART_DIAGNOSTIC


/-! Observe actual term elaboration without changing its term, expected type, or options.
These records are diagnostic only; ordinary whole-file checking remains required. -/
namespace P043OutgoingTermContext
open Lean Meta Elab Term
private def record (label phase : String) (expectedType? : Option Expr)
    (result? : Option Expr := none) : TermElabM Unit := do
  let opts ← getOptions
  let ctx ← readThe Lean.Core.Context
  let current ← IO.getNumHeartbeats
  pure ()
private def boundedFormat (fmt : Format) : Json := Id.run do
  let mut pending : Array Format := #[fmt]
  let mut texts : Array String := #[]
  let mut popped := 0
  let mut omittedLargeText := 0
  for _ in [:128] do
    if pending.isEmpty then break
    let current := pending.back!
    pending := pending.pop
    popped := popped + 1
    match current with
    | .append lhs rhs => pending := (pending.push rhs).push lhs
    | .group body _ | .nest _ body | .tag _ body => pending := pending.push body
    | .text value =>
      if texts.size < 16 then
        if value.utf8ByteSize <= 1024 then texts := texts.push value
        else omittedLargeText := omittedLargeText + 1
    | .align _ | .line | .nil => pure ()
  return Json.mkObj [("literal_text_fragments", toJson texts),
    ("format_nodes_popped", toJson popped), ("format_work_capped", toJson (!pending.isEmpty)),
    ("large_literal_texts_omitted", toJson omittedLargeText)]

private def boundedMessage (message : MessageData) : Json := Id.run do
  let mut pending : Array MessageData := #[message]
  let mut formats : Array Json := #[]
  let mut tags : Array String := #[]
  let mut contextBudgets : Array Nat := #[]
  let mut lazyNodes := 0
  let mut skippedTraceChildren := 0
  let mut popped := 0
  for _ in [:128] do
    if pending.isEmpty then break
    let current := pending.back!
    pending := pending.pop
    popped := popped + 1
    match current with
    | .compose lhs rhs => pending := (pending.push rhs).push lhs
    | .withContext context body =>
      if contextBudgets.size < 16 then
        contextBudgets := contextBudgets.push (Lean.maxHeartbeats.get context.opts)
      pending := pending.push body
    | .withNamingContext _ body | .nest _ body | .group body
    | .ofWidget _ body | .ofOriginatingSyntax _ body => pending := pending.push body
    | .tagged name body =>
      if tags.size < 16 then tags := tags.push name.toString
      pending := pending.push body
    | .ofFormatWithInfos value =>
      if formats.size < 16 then formats := formats.push (boundedFormat value.fmt)
    | .ofLazy .. => lazyNodes := lazyNodes + 1
    | .ofGoal .. => pure ()
    | .trace _ body children =>
      skippedTraceChildren := skippedTraceChildren + children.size
      pending := pending.push body
  return Json.mkObj [("message_nodes_popped", toJson popped),
    ("message_work_capped", toJson (!pending.isEmpty)), ("tags", toJson tags),
    ("message_context_maxHeartbeats", toJson contextBudgets),
    ("literal_formats", Json.arr formats), ("lazy_nodes_not_forced", toJson lazyNodes),
    ("trace_children_not_traversed", toJson skippedTraceChildren),
    ("expressions_not_pretty_printed", toJson true)]

private def recordException (label : String) (exception : Exception) : TermElabM Unit := do
  let ctx ← readThe Lean.Core.Context
  let current ← IO.getNumHeartbeats
  let detail := match exception with
    | .internal id _ => Json.mkObj [("kind", toJson "internal"), ("internal_id", toJson id.idx)]
    | .error ref message => Json.mkObj [("kind", toJson "error"),
        ("syntax_kind", toJson ref.getKind.toString), ("message", boundedMessage message)]
  pure ()

private def relayException (label : String) (action : TermElabM Expr) : TermElabM Expr := do
  try
    action
  catch exception =>
    try
      recordException label exception
    catch _ =>
      pure () -- Failure of diagnostic I/O never replaces the original exception.
    throw exception

syntax (name := p043OutgoingTermContext) "p043_outgoing_term% " str term:max : term
@[term_elab p043OutgoingTermContext]
def elabObservedTerm : TermElab := fun stx expectedType? => do
  let label := stx[1].isStrLit?.getD "invalid_label"
  record label "before" expectedType?
  try
    let result ← relayException label (elabTerm stx[2] expectedType?)
    record label "returned" expectedType? (some result)
    return result
  finally
    record label "after" expectedType?
end P043OutgoingTermContext

/-! Diagnostic-only argument observation. The independent elaboration is discarded
after restoring Term and Meta state; the original syntax is then elaborated with
the original expected type. Raw comparisons never decide definitional equality. -/
namespace P043OutgoingArgumentTypeDiagnostic
open Lean Meta Elab Term

private structure Difference where
  path : String
  expected : Expr
  actual : Expr

private structure Comparison where
  difference : Option Difference := none
  popped : Nat := 0
  uniquePairs : Nat := 0
  capped : Bool := false

private abbrev PairMemo := ExprStructMap (ExprStructMap Unit)

private def compareRaw (expected actual : Expr) (limit : Nat := 4096) : Comparison := Id.run do
  let mut pending : Array (String × Expr × Expr) := #[("argument_type", expected, actual)]
  let mut seen : PairMemo := {}
  let mut popped := 0
  let mut uniquePairs := 0
  for _ in [:limit] do
    if pending.isEmpty then
      return { popped, uniquePairs }
    let (path, lhs, rhs) := pending.back!
    pending := pending.pop
    popped := popped + 1
    let lhsKey := ExprStructEq.mk lhs
    let rhsKey := ExprStructEq.mk rhs
    let row := (seen[lhsKey]?).getD {}
    if (row[rhsKey]?).isSome then
      continue
    seen := seen.insert lhsKey (row.insert rhsKey ())
    uniquePairs := uniquePairs + 1
    let difference : Comparison := {
      difference := some { path, expected := lhs, actual := rhs }, popped, uniquePairs }
    match lhs, rhs with
    | .mdata _ body, _ => pending := pending.push (path, body, rhs)
    | _, .mdata _ body => pending := pending.push (path, lhs, body)
    | .app lf la, .app rf ra =>
      pending := (pending.push (path ++ ".argument", la, ra)).push (path ++ ".function", lf, rf)
    | .lam ln lt lb li, .lam rn rt rb ri
    | .forallE ln lt lb li, .forallE rn rt rb ri =>
      if ln != rn || li != ri then return difference
      pending := (pending.push (path ++ ".body", lb, rb)).push (path ++ ".binderType", lt, rt)
    | .letE ln lt lv lb li, .letE rn rt rv rb ri =>
      if ln != rn || li != ri then return difference
      pending := ((pending.push (path ++ ".letBody", lb, rb)).push
        (path ++ ".letValue", lv, rv)).push (path ++ ".letType", lt, rt)
    | .proj ln li lb, .proj rn ri rb =>
      if ln != rn || li != ri then return difference
      pending := pending.push (path ++ ".projectedValue", lb, rb)
    | .bvar li, .bvar ri => if li != ri then return difference
    | .fvar li, .fvar ri => if li != ri then return difference
    | .mvar li, .mvar ri => if li != ri then return difference
    | .sort ll, .sort rl => if ll != rl then return difference
    | .const ln ll, .const rn rl => if ln != rn || ll != rl then return difference
    | .lit ll, .lit rl => if ll != rl then return difference
    | _, _ => return difference
  return { popped, uniquePairs, capped := !pending.isEmpty }

private def brief (expr : Expr) : Json := Id.run do
  let mut head := expr
  let mut appArgs := 0
  let mut complete := false
  for _ in [:64] do
    match head with
    | .app fn _ => head := fn; appArgs := appArgs + 1
    | .mdata _ body => head := body
    | _ => complete := true; break
  let description := match head with
    | .const name levels => "const:" ++ name.toString ++ " levels=" ++ toString levels.length
    | .fvar id => "fvar:" ++ id.name.toString
    | .mvar id => "mvar:" ++ id.name.toString
    | .bvar index => "bvar:" ++ toString index
    | .sort _ => "sort"
    | .lam .. => "lambda"
    | .forallE .. => "forall"
    | .letE .. => "let"
    | .lit .. => "literal"
    | .proj name index _ => "projection:" ++ name.toString ++ "." ++ toString index
    | _ => "head_scan_capped"
  return Json.mkObj [
    ("head", toJson description), ("head_scan_complete", toJson complete),
    ("observed_app_args", toJson appArgs),
    ("approx_depth", toJson (toString expr.approxDepth)),
    ("hash", toJson (toString expr.hash)), ("has_mvars", toJson expr.hasMVar)]

private def localAliases (expr : Expr) : TermElabM Json := do
  let mut current := expr
  let mut rows : Array Json := #[]
  for _ in [:8] do
    match current with
    | .mdata _ body => current := body
    | .fvar id =>
      match (← getLCtx).find? id with
      | none => return Json.mkObj [("aliases", Json.arr rows), ("capped", toJson false)]
      | some decl =>
        let value? := decl.value? (allowNondep := true)
        rows := rows.push (Json.mkObj [
          ("fvar", toJson id.name.toString), ("user_name", toJson decl.userName.toString),
          ("type", brief decl.type), ("value", value?.map brief |>.getD Json.null)])
        match value? with
        | none => return Json.mkObj [("aliases", Json.arr rows), ("capped", toJson false)]
        | some value => current := value
    | _ => return Json.mkObj [("aliases", Json.arr rows), ("capped", toJson false),
        ("terminal_value", brief current)]
  return Json.mkObj [("aliases", Json.arr rows), ("capped", toJson true)]

private structure BoundedSpine where
  head : Expr
  args : Array Expr := #[]
  complete : Bool := false
  popped : Nat := 0

private def boundedSpine (expr : Expr) : BoundedSpine := Id.run do
  let mut head := expr
  let mut reversedArgs : Array Expr := #[]
  let mut popped := 0
  for _ in [:64] do
    popped := popped + 1
    match head with
    | .mdata _ body => head := body
    | .app fn arg => head := fn; reversedArgs := reversedArgs.push arg
    | _ => return { head, args := reversedArgs.reverse, complete := true, popped }
  return { head, args := reversedArgs.reverse, popped }

private structure RoutedComparison where
  route : String
  expected : Expr
  actual : Expr
  limit : Nat
  comparison : Comparison

private structure RoutedComparisons where
  rows : Array RoutedComparison := #[]
  expectedEqRecognized : Bool := false
  actualEqRecognized : Bool := false
  expectedTypeSpineComplete : Bool := false
  actualTypeSpineComplete : Bool := false
  expectedRhsIsMVar : Bool := false
  lhsExpectedSpineComplete : Bool := false
  lhsActualSpineComplete : Bool := false
  lhsArgumentAritiesMatch : Bool := false
  lhsArgumentRoutesComplete : Bool := false
  lhsArgumentCount : Nat := 0
  lhsArgumentPrefixOmitted : Nat := 0
  tailRoutes : Nat := 0
  tailTermination : String := "not_started"
  spinePops : Nat := 0

private def makeRoute (route : String) (expected actual : Expr) (limit : Nat) :
    RoutedComparison :=
  { route, expected, actual, limit, comparison := compareRaw expected actual limit }

private def rawEqSpine (spine : BoundedSpine) : Bool :=
  spine.complete && spine.head.isConstOf ``Eq && spine.args.size == 3

/- The allocation, including the separate whole comparison, is exactly bounded by
   512 + 256 + 512 + 256 + 128 + 8*192 + 4*224 = 4096 comparison work items.
   No comparison result is used to choose or construct a proof term. -/
private def routeEqComparisons (expected actual : Expr) : RoutedComparisons := Id.run do
  let lhsEq := boundedSpine expected
  let rhsEq := boundedSpine actual
  let mut result : RoutedComparisons := {
    expectedEqRecognized := rawEqSpine lhsEq
    actualEqRecognized := rawEqSpine rhsEq
    expectedTypeSpineComplete := lhsEq.complete
    actualTypeSpineComplete := rhsEq.complete
    spinePops := lhsEq.popped + rhsEq.popped }
  if !result.expectedEqRecognized || !result.actualEqRecognized then return result
  let carrierExpected := lhsEq.args[0]!
  let carrierActual := rhsEq.args[0]!
  let leftExpected := lhsEq.args[1]!
  let leftActual := rhsEq.args[1]!
  let rightExpected := lhsEq.args[2]!
  let rightActual := rhsEq.args[2]!
  result := { result with
    expectedRhsIsMVar := rightExpected.isMVar
    rows := #[makeRoute "Eq.carrier" carrierExpected carrierActual 256,
      makeRoute "Eq.left" leftExpected leftActual 512,
      makeRoute "Eq.right" rightExpected rightActual 256] }
  let lhsSpine := boundedSpine leftExpected
  let rhsSpine := boundedSpine leftActual
  result := { result with
    spinePops := result.spinePops + lhsSpine.popped + rhsSpine.popped
    lhsExpectedSpineComplete := lhsSpine.complete
    lhsActualSpineComplete := rhsSpine.complete
    lhsArgumentAritiesMatch := lhsSpine.complete && rhsSpine.complete &&
      lhsSpine.args.size == rhsSpine.args.size }
  if lhsSpine.complete && rhsSpine.complete then
    let headRow := makeRoute "Eq.left.application_head" lhsSpine.head rhsSpine.head 128
    result := { result with rows := result.rows.push headRow }
    if lhsSpine.args.size == rhsSpine.args.size then
      let start := lhsSpine.args.size - 8
      result := { result with
        lhsArgumentRoutesComplete := start == 0
        lhsArgumentCount := lhsSpine.args.size
        lhsArgumentPrefixOmitted := start }
      for index in [start:lhsSpine.args.size] do
        let argRow := makeRoute ("Eq.left.argument[" ++ toString index ++ "]")
          lhsSpine.args[index]! rhsSpine.args[index]! 192
        result := { result with rows := result.rows.push argRow }
  let mut lhsTail := leftExpected
  let mut rhsTail := leftActual
  result := { result with tailTermination := "depth_limit" }
  for depth in [:4] do
    let lhsTailSpine := boundedSpine lhsTail
    let rhsTailSpine := boundedSpine rhsTail
    result := { result with
      spinePops := result.spinePops + lhsTailSpine.popped + rhsTailSpine.popped }
    if !lhsTailSpine.complete || !rhsTailSpine.complete then
      result := { result with tailTermination := "spine_scan_capped" }; break
    if lhsTailSpine.args.size != rhsTailSpine.args.size then
      result := { result with tailTermination := "raw_argument_count_differs" }; break
    if lhsTailSpine.args.isEmpty then
      result := { result with tailTermination := "no_more_application_arguments" }; break
    lhsTail := lhsTailSpine.args.back!
    rhsTail := rhsTailSpine.args.back!
    let tailRow := makeRoute ("Eq.left.last_argument_depth[" ++ toString (depth + 1) ++ "]")
      lhsTail rhsTail 224
    result := { result with
      tailRoutes := result.tailRoutes + 1
      rows := result.rows.push tailRow }
  return result

private def routeJson (row : RoutedComparison) : TermElabM Json := do
  let cmp := row.comparison
  let difference ← match cmp.difference with
    | none => pure Json.null
    | some difference => pure (Json.mkObj [
        ("path", toJson difference.path),
        ("expected", brief difference.expected), ("actual", brief difference.actual),
        ("expected_local_aliases", ← localAliases difference.expected),
        ("actual_local_aliases", ← localAliases difference.actual)])
  return Json.mkObj [
    ("route", toJson row.route), ("expected", brief row.expected), ("actual", brief row.actual),
    ("work_limit", toJson row.limit), ("work_items_popped", toJson cmp.popped),
    ("unique_pairs", toJson cmp.uniquePairs), ("comparison_capped", toJson cmp.capped),
    ("first_raw_difference_ignoring_metadata", difference),
    ("raw_agreement_observed", toJson (cmp.difference.isNone && !cmp.capped)),
    ("definitional_equality_decided", toJson false)]

private def routedComparisonJson (whole : Comparison) (expected actual : Expr) :
    TermElabM Json := do
  let routed := routeEqComparisons expected actual
  let mut rows : Array Json := #[]
  let mut popped := whole.popped
  let mut reserved := 512
  for row in routed.rows do
    rows := rows.push (← routeJson row)
    popped := popped + row.comparison.popped
    reserved := reserved + row.limit
  return Json.mkObj [
    ("global_comparison_work_limit", toJson (4096 : Nat)),
    ("global_comparison_work_reserved", toJson reserved),
    ("global_comparison_work_items_popped", toJson popped),
    ("global_budget_respected", toJson (reserved <= 4096 && popped <= reserved)),
    ("whole_comparison_work_limit", toJson (512 : Nat)),
    ("expected_raw_Eq_recognized", toJson routed.expectedEqRecognized),
    ("actual_raw_Eq_recognized", toJson routed.actualEqRecognized),
    ("expected_type_spine_complete", toJson routed.expectedTypeSpineComplete),
    ("actual_type_spine_complete", toJson routed.actualTypeSpineComplete),
    ("expected_rhs_is_metavariable", toJson routed.expectedRhsIsMVar),
    ("metavariable_or_raw_difference_is_not_a_type_error_verdict", toJson true),
    ("lhs_application_argument_routes_complete", toJson routed.lhsArgumentRoutesComplete),
    ("lhs_expected_spine_complete", toJson routed.lhsExpectedSpineComplete),
    ("lhs_actual_spine_complete", toJson routed.lhsActualSpineComplete),
    ("lhs_raw_argument_counts_match", toJson routed.lhsArgumentAritiesMatch),
    ("lhs_application_argument_count", toJson routed.lhsArgumentCount),
    ("lhs_application_argument_prefix_omitted", toJson routed.lhsArgumentPrefixOmitted),
    ("lhs_last_argument_routes", toJson routed.tailRoutes),
    ("lhs_last_argument_route_termination", toJson routed.tailTermination),
    ("bounded_spine_work_items", toJson routed.spinePops),
    ("spine_scan_limit_each", toJson (64 : Nat)),
    ("unfolding_or_unification_performed_by_routing", toJson false),
    ("pointer_or_Expr_equality_shortcut_used", toJson false),
    ("components", Json.arr rows), ("formal_pass", toJson false)]


private def restoringObservation (action : TermElabM Json) : TermElabM Json := do
  let saved ← saveState
  try
    action
  catch exception =>
    if exception.isInterrupt then throw exception
    return Json.mkObj [
      ("independent_observation_raised", toJson true),
      ("exception_text_not_forced", toJson true),
      ("ordinary_elaboration_still_required", toJson true)]
  finally
    saved.restore (restoreInfo := true)

syntax (name := p043OutgoingArgumentTypes)
  "p043_outgoing_argument_types% " str term:max : term

@[term_elab p043OutgoingArgumentTypes]
def elabArgument : TermElab := fun stx expectedType? => do
  let label := stx[1].isStrLit?.getD "invalid_label"
  let before ← IO.getNumHeartbeats
  let observation ← restoringObservation do
    let value ← withoutErrToSorry (elabTerm stx[2] none)
    let actual ← instantiateMVars (← inferType value)
    let expected? ← expectedType?.mapM instantiateMVars
    let comparison ← match expected? with
      | none => pure Json.null
      | some expected => do
        let cmp := compareRaw expected actual 512
        let difference ← match cmp.difference with
          | none => pure Json.null
          | some difference => pure (Json.mkObj [
              ("path", toJson difference.path),
              ("expected", brief difference.expected), ("actual", brief difference.actual),
              ("expected_local_aliases", ← localAliases difference.expected),
              ("actual_local_aliases", ← localAliases difference.actual)])
        pure (Json.mkObj [
          ("expected_type", brief expected),
          ("routed_eq_components", ← routedComparisonJson cmp expected actual),
          ("first_raw_difference_ignoring_metadata", difference),
          ("work_items_popped", toJson cmp.popped), ("unique_pairs", toJson cmp.uniquePairs),
          ("comparison_capped", toJson cmp.capped),
          ("raw_agreement_observed", toJson (cmp.difference.isNone && !cmp.capped)),
          ("definitional_equality_decided", toJson false)])
    pure (Json.mkObj [
      ("term", brief value), ("actual_type", brief actual),
      ("comparison", comparison), ("independent_observation_raised", toJson false)])
  let after ← IO.getNumHeartbeats
  pure ()
  let result ← elabTerm stx[2] expectedType?
  pure ()
  return result

end P043OutgoingArgumentTypeDiagnostic


/-! The unchanged scalar field and its two linear readbacks, proved on abstract
multilinear maps before substituting the original geometric dictionaries. -/
namespace P043OutgoingAbstractScalarRead
universe uE uV uW uZ
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {V : Type uV} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {W : Type uW} [NormedAddCommGroup W] [NormedSpace ℝ W]
  {Z : Type uZ} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {r : ℕ}

noncomputable def scaledField (t : E → ContinuousMultilinearMap ℝ (fun _ : Fin r => E) V)
    (rho : E → ℝ) : E → ContinuousMultilinearMap ℝ (fun _ : Fin r => E) V :=
  fun u => rho u • t u

theorem coordinates_read
    (e : V ≃ₗᵢ[ℝ] W) (f : W ≃ₗᵢ[ℝ] Z)
    (t : E → ContinuousMultilinearMap ℝ (fun _ : Fin r => E) V)
    (l : E → ContinuousMultilinearMap ℝ (fun _ : Fin r => E) Z)
    (s : E → ContinuousMultilinearMap ℝ (fun _ : Fin r => E) W)
    (rho : E → ℝ) (U : Set E)
    (hraw : ∀ u v, (e.trans f) (t u v) = l u v)
    (hread : ∀ u ∈ U, ∀ v, s u v = rho u • f.symm (l u v)) :
    ∀ u ∈ U, ∀ v, e (scaledField t rho u v) = s u v := by
  intro u hu v
  have hcoords : e (t u v) = f.symm (l u v) := by
    apply f.injective
    exact (hraw u v).trans (f.apply_symm_apply (l u v)).symm
  have hscaled : e (scaledField t rho u v) = rho u • f.symm (l u v) := by
    change e ((rho u • t u) v) = _
    rw [ContinuousMultilinearMap.smul_apply, map_smul, hcoords]
  exact hscaled.trans (hread u hu v).symm

theorem colour_read
    (e : V ≃ₗᵢ[ℝ] W) (f : W ≃ₗᵢ[ℝ] Z)
    (t : E → ContinuousMultilinearMap ℝ (fun _ : Fin r => E) V)
    (s : E → ContinuousMultilinearMap ℝ (fun _ : Fin r => E) W)
    (l : E → ContinuousMultilinearMap ℝ (fun _ : Fin r => E) Z)
    (rho : E → ℝ) (U : Set E)
    (hraw : ∀ u ∈ U, ∀ v, e (t u v) = s u v)
    (hread : ∀ u ∈ U, ∀ v, l u v = rho u • f (s u v)) :
    ∀ u ∈ U, ∀ v, (e.trans f) (scaledField t rho u v) = l u v := by
  intro u hu v
  have hscaled : (e.trans f) (scaledField t rho u v) = rho u • f (s u v) := by
    change (e.trans f) ((rho u • t u) v) = _
    calc
      (e.trans f) ((rho u • t u) v) = rho u • (e.trans f) (t u v) := by
        rw [ContinuousMultilinearMap.smul_apply, map_smul]
      _ = rho u • f (s u v) := congrArg (fun z : W => rho u • f z) (hraw u hu v)
  exact hscaled.trans (hread u hu v).symm

#print axioms scaledField
#print axioms coordinates_read
#print axioms colour_read
end P043OutgoingAbstractScalarRead

/-! Infer only the already stored type of the complete proof constant. Ordinary
public theorem elaboration, original API checking and the strict kernel remain. -/
open Lean Meta Elab Term in
elab "p043_outgoing_whole_constant_type% " term:term:max : term => do
  let value ← elabTerm term none
  synthesizeSyntheticMVarsNoPostponing
  let value ← instantiateMVars value
  let .const _ _ := value.consumeMData
    | throwError "Outgoing whole type requires an unapplied proof constant"
  let type ← instantiateMVars (← inferType value)
  if value.hasMVar || type.hasMVar then
    throwError "Unresolved metavariables in outgoing whole type"
  return type

/-! Preserved helper: P043GlobalOutgoingColumnEnergy. -/
section P043GlobalOutgoingChartEnergyAssemblyPart3


/-! The actual outgoing g-column estimate in any original positive cap
chart at the copied point. All differential slots use the real partial
chart map; the same-Q compact norm is retained. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 240000
set_option maxRecDepth 8192
open Set Function Filter Manifold
open scoped Topology ContDiff Manifold BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043GlobalOutgoingColumnEnergy

universe uE uV uW uZ
/-- Recover the same coordinates through the unchanged composite colour map. -/
private theorem coordinates_of_colour
    {V : Type uV} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {W : Type uW} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {Z : Type uZ} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (e : V ≃ₗᵢ[ℝ] W) (f : W ≃ₗᵢ[ℝ] Z) (v : V) (z : Z)
    (h : (e.trans f) v = z) : e v = f.symm z := by
  apply f.injective
  exact h.trans (f.apply_symm_apply z).symm

/-- The original scalar and multilinear value commute with this linear colour. -/
private theorem colour_smul_of_value
    {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {V : Type uV} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {W : Type uW} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {r : ℕ} (F : V ≃ₗᵢ[ℝ] W) (c : ℝ)
    (t : ContinuousMultilinearMap ℝ (fun _ : Fin r => E) V)
    (v : Fin r → E) (b : W) (hvalue : F (t v) = b) :
    F ((c • t) v) = c • b := by
  calc
    F ((c • t) v) = c • F (t v) := by
      rw [ContinuousMultilinearMap.smul_apply, map_smul]
    _ = c • b := congrArg (fun a : W => c • a) hvalue

#print axioms coordinates_of_colour
#print axioms colour_smul_of_value

open Geometry.GG02.NormalizedFamily809 Geometry.GG26CanonicalFibre GG28Construction
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint ASDCharacteristicNumbers
open KnotHolonomy.FullContracts20261013.ASDNormalConventions
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001 SourceActualTwoCapCompact001
open SourceActualIncomingUnknotCollar001 GG40OutgoingAuxiliary Geometry.GG40OutgoingAuxiliary
open P043NativeMultiplierEnergy P043NativeTensorAlgebra NativeFiniteJets P037OriginalFlat P039FlatSignedSource
open P043RotationNativeCoordinates P043RotationNativeLocalField
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hn : 0<n) [NeZero n] (anchor : Circle)
  (w : P037SameWitness.Paired x d n S hn anchor) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S) (pos : PositiveNormalConvention S)
  (hR : ReductionEndCondition S.bundle S.normalReduction)
local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
local instance : T2Space (ActualTwoCapAttachment x d S.completion) :=
  actualTwoCapAttachment_t2Space x d S.completion
local instance : CompactSpace (ActualTwoCapAttachment x d S.completion) :=
  actualTwoCapAttachment_compactSpace x d S.completion
local notation "J" => Normalized809Index x d n S
local notation "QF" => P037PairedNative.originalCoefficientFamily x d n S hn anchor w hS hAb pos hR
local notation "D7" j => P037PairedNative.atlas x d n S hn anchor w j
local notation "D8" j => P043GlobalAddedChartData.D8 x d n S hn anchor w hS j
local notation "F0" => selectedFibre x d n S hS hAb anchor hn w.Q.D7
local notation "C0" => D01NativeCore.originalCoefficients w.Q.D7.native w.Q.D8.metric F0
  (P026Connection.selectedCoefficients x d S hS hAb anchor hn w.Q.D7)
local notation "V" => InitialFibre x d S hS hAb anchor
local instance : NormedAddCommGroup V := P043InitialFibreInstances.normed x d S hS hAb anchor
local instance : InnerProductSpace ℝ V := P043InitialFibreInstances.inner x d S hS hAb anchor
local notation "N" => ActualOutgoingAuxiliaryNativeCap x d n hn
local instance : T2Space N := outgoingNativeAuxiliary_hausdorff x d n hn
local notation "CS" => P037OutgoingAtlas.chartedSpace x d n hn S anchor w.B
local notation "Cs" => P043OutgoingPhysical.oldCharts x d n hn S anchor w.B hS
local notation "cov" => P043OutgoingPhysical.oldCharts_cover x d n hn S anchor w.B hS
local notation "Aq" => P037OutgoingOriented.nativeAtlas x d n hn S anchor w.B hS
local notation "gq" => P037OutgoingOriented.nativeMetric x d n hn S anchor w.B hS
local notation "Cq" => coefficients x d S hS hAb anchor Aq gq
local notation "param" => P043RotationOutgoingCapParameter.parameter x d n hn S anchor w.B hS
local notation "g" => P043RotationPhysicalCutoff.gC x d n S hn anchor w.B
variable (r : ℕ) (a : P043GlobalOutgoingChartJets.CapCore x d n hn S hS hAb anchor w r)
  (s : Normalized809Index x d n S→E4→NativeOrdered 4 r AdjointModel)
  (hsm : ∀i,ContDiffOn ℝ ∞ (s i) (normalized809Family x d n S hn w.Q.D7.charts.beta i).domain)
  (hcov : ∀{i j}(A : P026FullBundle.Arrow x d n S hn w.Q.D7.charts.beta i j) z,
    z∈A.base.source→∀v:Fin r→E4,s j (A.base z) (fun k=>fderiv ℝ A.base z (v k))=(P037PairedNative.originalCoefficientFamily x d n S hn anchor w hS hAb pos hR).E A z (s i z v))
  (hread : letI := P037OutgoingAtlas.chartedSpace x d n hn S anchor w.B;
    ∀q : Geometry.GG02.Outgoing809.actual962FullPiece x d n,∀z,
    z∈(normalized809Family x d n S hn w.Q.D7.charts.beta (.inl q)).domain→
    ∀v : Fin r→E4,s (.inl q) z v=
      P043RotationPhysicalCutoff.gC x d n S hn anchor w.B
        ((normalized809Family x d n S hn w.Q.D7.charts.beta (.inl q)).projection z) •
        (initialFrame S hS hAb anchor).symm
          (localField x d S hS hAb anchor (𝓡 4)
            (P043OutgoingPhysical.oldCharts x d n hn S anchor w.B hS)
            (P043OutgoingPhysical.oldCharts_cover x d n hn S anchor w.B hS) a
            (P043RotationOutgoingCapParameter.parameter x d n hn S anchor w.B hS q) z v))


set_option maxHeartbeats 500000 in -- CP369 measured cumulative-budget headroom; kernel/API unchanged
include hread in
private def p043ForwardOriginalEnergyProof (m : ℕ) (B : ℝ) (hB : 0≤B)
    (hb : ∀j k,k≤m→∀i z,z∈(D7 j).native.domain i→
      coefficientL1 (Geometry.GG37.nativeMetricFrame (D7 j).native (D8 j).metric i z)
        (P043NativeScalarJets.field (D7 j).native (D8 j).metric g k i z)≤B)
    (i : w.Q.D7.native.Chart) (z : E4) (hz : z∈w.Q.D7.native.domain i)
    (q : Geometry.GG02.Outgoing809.actual962FullPiece x d n) (j : (Aq).Chart) (y : E4)
    (hy : y∈P043GlobalOutgoingChartMetric.copyDomain x d n hn S anchor w hS q j)
    (hp : w.Q.D7.native.projection i z=(D7 (.inl q)).native.projection (0 : Fin (w.Q.D7.charts.finite.size + 1)) y) := by
  letI := CS
  let jj : J := .inl q
  letI : NormedAddCommGroup (selectedFibre x d n S hS hAb anchor hn (D7 jj) (0 : Fin (w.Q.D7.charts.finite.size + 1))) :=
    GG28Construction.selectedFibreNormed x d n S hS hAb anchor hn (D7 jj) (0 : Fin (w.Q.D7.charts.finite.size + 1))
  letI : InnerProductSpace ℝ (selectedFibre x d n S hS hAb anchor hn (D7 jj) (0 : Fin (w.Q.D7.charts.finite.size + 1))) :=
    GG28Construction.selectedFibreInner x d n S hS hAb anchor hn (D7 jj) (0 : Fin (w.Q.D7.charts.finite.size + 1))
  letI : NormedSpace ℝ (selectedFibre x d n S hS hAb anchor hn (D7 jj) (0 : Fin (w.Q.D7.charts.finite.size + 1))) :=
    (GG28Construction.selectedFibreInner x d n S hS hAb anchor hn (D7 jj) (0 : Fin (w.Q.D7.charts.finite.size + 1))).toNormedSpace
  letI : Module ℝ (selectedFibre x d n S hS hAb anchor hn (D7 jj) (0 : Fin (w.Q.D7.charts.finite.size + 1))) :=
    (GG28Construction.selectedFibreInner x d n S hS hAb anchor hn (D7 jj) (0 : Fin (w.Q.D7.charts.finite.size + 1))).toNormedSpace.toModule
  letI actualFibreTopologicalAddGroup : IsTopologicalAddGroup (selectedFibre x d n S hS hAb anchor hn (D7 jj) (0 : Fin (w.Q.D7.charts.finite.size + 1))) :=
    @SeminormedAddCommGroup.toIsTopologicalAddGroup (selectedFibre x d n S hS hAb anchor hn (D7 jj) (0 : Fin (w.Q.D7.charts.finite.size + 1)))
      (GG28Construction.selectedFibreNormed x d n S hS hAb anchor hn (D7 jj) (0 : Fin (w.Q.D7.charts.finite.size + 1))).toSeminormedAddCommGroup
  letI : ContinuousAdd (selectedFibre x d n S hS hAb anchor hn (D7 jj) (0 : Fin (w.Q.D7.charts.finite.size + 1))) :=
    actualFibreTopologicalAddGroup.toContinuousAdd
  let F := P043GlobalOutgoingChartJets.colour x d n hn S hS hAb anchor w q
  letI : AddCommMonoid (NativeOrdered 4 r
      (selectedFibre x d n S hS hAb anchor hn (D7 jj) (0 : Fin (w.Q.D7.charts.finite.size + 1)))) :=
    ContinuousMultilinearMap.addCommMonoid (R := ℝ)
      (M₁ := fun _ : Fin r => NativeE 4)
      (M₂ := selectedFibre x d n S hS hAb anchor hn (D7 jj) (0 : Fin (w.Q.D7.charts.finite.size + 1)))
  letI : TopologicalSpace (NativeOrdered 4 r
      (selectedFibre x d n S hS hAb anchor hn (D7 jj) (0 : Fin (w.Q.D7.charts.finite.size + 1)))) :=
    ContinuousMultilinearMap.instTopologicalSpace (𝕜 := ℝ)
      (E := fun _ : Fin r => NativeE 4) (F := selectedFibre x d n S hS hAb anchor hn (D7 jj) (0 : Fin (w.Q.D7.charts.finite.size + 1)))
  let post : NativeOrdered 4 r V→L[ℝ]NativeOrdered 4 r
      (selectedFibre x d n S hS hAb anchor hn (D7 jj) (0 : Fin (w.Q.D7.charts.finite.size + 1))) :=
    ContinuousLinearMap.compContinuousMultilinearMapL ℝ (fun _ : Fin r=>E4) V _
      F.symm.toContinuousLinearEquiv.toContinuousLinearMap
  let raw := fun u=>post (localField x d S hS hAb anchor (𝓡 4) Cs cov a (param q) u)
  let rho := fun u=>g ((D7 jj).native.projection (0 : Fin (w.Q.D7.charts.finite.size + 1)) u)
  let U := P043GlobalOutgoingChartMetric.copyDomain x d n hn S anchor w hS q j
  have hU : IsOpen U := P043GlobalOutgoingChartMetric.copyDomain_open x d n hn S anchor w hS q j
  have ht : ContDiffOn ℝ ∞ raw U := post.contDiff.comp_contDiffOn
    ((localField_smooth x d S hS hAb anchor (𝓡 4) Cs cov a (param q)).mono (fun _ hu=>hu.2.1))
  have hf : ∀u,∀v : Fin r→E4,F (raw u v)=localField x d S hS hAb anchor (𝓡 4) Cs cov a (param q) u v := by
    intro u v
    exact F.apply_symm_apply _
  have hrho : ContDiffOn ℝ ∞ rho U := by
    have hbeta : w.Q.D7.charts.beta=w.B.D.charts.beta :=
      congrArg (fun D : GG07Data x d n S hn=>D.charts.beta) w.chart_eq
    have hsNormalized : ContDiffOn ℝ ∞
        (fun u : E4 => g ((normalized809Family x d n S hn w.Q.D7.charts.beta jj).projection u))
        (normalized809Family x d n S hn w.Q.D7.charts.beta jj).domain := by
      simpa only [hbeta,Function.comp_def] using
        P043RotationPhysicalCutoff.compact_g_smooth x d n S hn anchor w.B jj
    have hs : ContDiffOn ℝ ∞ rho ((D7 jj).native.domain (0 : Fin (w.Q.D7.charts.finite.size + 1))) :=
      hsNormalized
    exact hs.mono (fun _ hu=>hu.1)
  have hAdded := P043GlobalAddedChartEnergy.energy_at_added x d n S hn anchor w hS hAb pos hR
    r s hsm hcov jj m i z y hz hy.1 hp
  have hLocalRead := p043_outgoing_term% "forward_readback" (
    P043OutgoingAbstractScalarRead.coordinates_read
      (selectedCoordinates x d n S hS hAb anchor hn (D7 jj) (0 : Fin (w.Q.D7.charts.finite.size + 1)))
      (initialFrame S hS hAb anchor) raw
      (localField x d S hS hAb anchor (𝓡 4) Cs cov a (param q))
      (s jj) rho U hf (fun u hu v => hread q u hu.1 v))
  have hLocalBase := p043_outgoing_term% "forward_energy_fixed" (
    P043GlobalAddedChartEnergy.added_energy_of_local
    x d n S hn anchor w hS hAb pos hR r s hsm (@hcov) jj m)
  let scaled := p043_outgoing_term% "forward_scaled_field" (
    P043OutgoingAbstractScalarRead.scaledField raw rho)
  have hLocalField := p043_outgoing_term% "forward_energy_actual_field" (hLocalBase scaled)
  have hLocalDomain := p043_outgoing_term% "forward_energy_domain" (hLocalField U hU (fun _ hu=>hu.1))
  have hLocal := p043_outgoing_term% "forward_energy_readback" (hLocalDomain hLocalRead y hy)
  have hBound := p043_outgoing_term% "forward_original_bound" (
    P043GlobalOutgoingChartEnergy.multiplied_energy x d n hn S hS hAb anchor w q a
    j raw rho U hU (Subset.refl _) ht hrho (fun u _ v=>hf u v) m B hB y hy
    (fun k hk=>hb jj k hk (0 : Fin (w.Q.D7.charts.finite.size + 1)) y hy.1))
  exact p043_outgoing_term% "forward_original_final_exact" (
    le_of_eq_of_le (hAdded.trans hLocal) hBound)


theorem at_outgoing_chart :
    p043_outgoing_whole_constant_type% (@p043ForwardOriginalEnergyProof.{u}) :=
  @p043ForwardOriginalEnergyProof.{u}

run_cmd do
  let privateInfo ← Lean.getConstInfo ``p043ForwardOriginalEnergyProof
  let publicInfo ← Lean.getConstInfo ``at_outgoing_chart
  let publicValue ← match publicInfo with
    | .thmInfo info => pure info.value
    | _ => throwError "Original outgoing forward energy must remain an ordinary theorem"
  unless publicInfo.type == privateInfo.type && publicInfo.levelParams == privateInfo.levelParams do
    throwError "Outgoing energy alias changed its complete proof type or universes"
  unless publicValue.consumeMData == Lean.Expr.const privateInfo.name
      (privateInfo.levelParams.map Lean.Level.param) do
    throwError "Outgoing energy alias is not the unapplied whole proof constant"
  let rec telescope : Lean.Expr → Array (Lean.Name × Lean.BinderInfo × UInt64)
    | .forallE name type body info => #[(name, info, type.hash)] ++ telescope body
    | .mdata _ body => telescope body
    | _ => #[]
  let binders := telescope publicInfo.type
  let expectedNames : Array String :=
    #["x", "d", "n", "S", "hn", "", "anchor", "w", "hS", "hAb", "pos", "hR",
      "r", "a", "s", "hsm", "hcov", "hread", "m", "B", "hB", "hb", "i", "z", "hz",
      "q", "j", "y", "hy", "hp"]
  unless binders.size == expectedNames.size && binders == telescope privateInfo.type do
    throwError "Outgoing energy changed the complete original30-argument telescope"
  for index in [:expectedNames.size] do
    let (name, info, _) := binders[index]!
    let expectedInfo := if index == 5 then Lean.BinderInfo.instImplicit else Lean.BinderInfo.default
    unless info == expectedInfo do
      throwError "Outgoing energy changed original argument explicitness"
    if index != 5 then
      unless name == Lean.Name.mkSimple expectedNames[index]! do
        throwError "Outgoing energy changed original argument name or order"
  pure ()

#check (fun (m : ℕ) (B : ℝ) (hB : 0≤B)
    (hb : ∀j k,k≤m→∀i z,z∈(D7 j).native.domain i→
      coefficientL1 (Geometry.GG37.nativeMetricFrame (D7 j).native (D8 j).metric i z)
        (P043NativeScalarJets.field (D7 j).native (D8 j).metric g k i z)≤B)
    (i : w.Q.D7.native.Chart) (z : E4) (hz : z∈w.Q.D7.native.domain i)
    (q : Geometry.GG02.Outgoing809.actual962FullPiece x d n) (j : (Aq).Chart) (y : E4)
    (hy : y∈P043GlobalOutgoingChartMetric.copyDomain x d n hn S anchor w hS q j)
    (hp : w.Q.D7.native.projection i z=(D7 (.inl q)).native.projection (0 : Fin (w.Q.D7.charts.finite.size + 1)) y) =>
  (at_outgoing_chart x d n S hn anchor w hS hAb pos hR
    r a s hsm (@hcov) hread m B hB hb i z hz q j y hy hp :
    letI := CS
    nativeJetEnergy C0 w.Q.D8.metric
      (P043GlobalAddedChartEnergy.baseCore x d n S hn anchor w hS hAb pos hR r s hsm hcov) m i z≤
      (multiplierBudget 4 r m B)^2*nativeJetEnergy Cq gq a m j
        (P043GlobalOutgoingChartMetric.coordinateChange x d n hn S anchor w hS q j y)))


#print axioms at_outgoing_chart
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043GlobalOutgoingColumnEnergy

end
end P043GlobalOutgoingChartEnergyAssemblyPart3

/-! Preserved helper: P043GlobalOutgoingInverseColumnEnergy. -/
section P043GlobalOutgoingChartEnergyAssemblyPart4


/-! The reversed outgoing g-column estimate through the genuine cap
parameter and every true covariant slot. The compact source, physical cap
metric, and the actual ordered fields remain unchanged. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 240000
set_option maxRecDepth 8192
open Set Function Filter Manifold
open scoped Topology ContDiff Manifold BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043GlobalOutgoingInverseColumnEnergy

universe uE uV uW
/-- Scalar multiplication commutes with the unchanged colour map on each
actual tensor value. The abstract proof avoids rewriting geometric dictionaries. -/
private theorem colour_smul_of_value
    {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {V : Type uV} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {W : Type uW} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {r : ℕ} (F : V ≃ₗᵢ[ℝ] W) (c : ℝ)
    (t : ContinuousMultilinearMap ℝ (fun _ : Fin r => E) V)
    (v : Fin r → E) (b : W) (hvalue : F (t v) = b) :
    F ((c • t) v) = c • b := by
  calc
    F ((c • t) v) = c • F (t v) := by
      rw [ContinuousMultilinearMap.smul_apply, map_smul]
    _ = c • b := congrArg (fun a : W => c • a) hvalue

universe uZ
/-- The same scalar readback through the unchanged two colour factors. -/
private theorem colour_trans_smul_of_coordinates
    {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {V : Type uV} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {W : Type uW} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {Z : Type uZ} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {r : ℕ} (e : V ≃ₗᵢ[ℝ] W) (f : W ≃ₗᵢ[ℝ] Z) (c : ℝ)
    (t : ContinuousMultilinearMap ℝ (fun _ : Fin r => E) V)
    (v : Fin r → E) (b : W) (hvalue : e (t v) = b) :
    (e.trans f) ((c • t) v) = c • f b := by
  calc
    (e.trans f) ((c • t) v) = c • (e.trans f) (t v) := by
      rw [ContinuousMultilinearMap.smul_apply, map_smul]
    _ = c • f b := congrArg (fun z : W => c • f z) hvalue

#print axioms colour_trans_smul_of_coordinates

open Geometry.GG02.NormalizedFamily809 Geometry.GG26CanonicalFibre GG28Construction
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint ASDCharacteristicNumbers
open KnotHolonomy.FullContracts20261013.ASDNormalConventions
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001 SourceActualTwoCapCompact001
open SourceActualIncomingUnknotCollar001 GG40OutgoingAuxiliary Geometry.GG40OutgoingAuxiliary
open P043NativeMultiplierEnergy P043NativeTensorAlgebra NativeFiniteJets P037OriginalFlat P039FlatSignedSource
open P043RotationNativeCoordinates P043RotationNativeLocalField
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hn : 0<n) [NeZero n] (anchor : Circle)
  (w : P037SameWitness.Paired x d n S hn anchor) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S) (pos : PositiveNormalConvention S)
  (hR : ReductionEndCondition S.bundle S.normalReduction)
local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
local instance : T2Space (ActualTwoCapAttachment x d S.completion) :=
  actualTwoCapAttachment_t2Space x d S.completion
local instance : CompactSpace (ActualTwoCapAttachment x d S.completion) :=
  actualTwoCapAttachment_compactSpace x d S.completion
local notation "J" => Normalized809Index x d n S
local notation "QF" => P037PairedNative.originalCoefficientFamily x d n S hn anchor w hS hAb pos hR
local notation "D7" j => P037PairedNative.atlas x d n S hn anchor w j
local notation "D8" j => P043GlobalAddedChartData.D8 x d n S hn anchor w hS j
local notation "F0" => selectedFibre x d n S hS hAb anchor hn w.Q.D7
local notation "C0" => D01NativeCore.originalCoefficients w.Q.D7.native w.Q.D8.metric F0
  (P026Connection.selectedCoefficients x d S hS hAb anchor hn w.Q.D7)
local notation "V" => InitialFibre x d S hS hAb anchor
local instance : NormedAddCommGroup V := P043InitialFibreInstances.normed x d S hS hAb anchor
local instance : InnerProductSpace ℝ V := P043InitialFibreInstances.inner x d S hS hAb anchor
local notation "N" => ActualOutgoingAuxiliaryNativeCap x d n hn
local instance : T2Space N := outgoingNativeAuxiliary_hausdorff x d n hn
local notation "CS" => P037OutgoingAtlas.chartedSpace x d n hn S anchor w.B
local notation "Cs" => P043OutgoingPhysical.oldCharts x d n hn S anchor w.B hS
local notation "cov" => P043OutgoingPhysical.oldCharts_cover x d n hn S anchor w.B hS
local notation "Aq" => P037OutgoingOriented.nativeAtlas x d n hn S anchor w.B hS
local notation "gq" => P037OutgoingOriented.nativeMetric x d n hn S anchor w.B hS
local notation "Cq" => coefficients x d S hS hAb anchor Aq gq
local notation "param" => P043RotationOutgoingCapParameter.parameter x d n hn S anchor w.B hS
local notation "g" => P043RotationPhysicalCutoff.gC x d n S hn anchor w.B

local notation "FA" j => selectedFibre x d n S hS hAb anchor hn (D7 j)
local notation "CA" j => D01NativeCore.originalCoefficients (D7 j).native (D8 j).metric (FA j)
  (P026Connection.selectedCoefficients x d S hS hAb anchor hn (D7 j))
variable (r : ℕ) (a : P043GlobalOutgoingChartJets.CapCore x d n hn S hS hAb anchor w r)
  (s : Normalized809Index x d n S→E4→NativeOrdered 4 r AdjointModel)
  (hsm : ∀i,ContDiffOn ℝ ∞ (s i) (normalized809Family x d n S hn w.Q.D7.charts.beta i).domain)
  (hcov : ∀{i j}(A : P026FullBundle.Arrow x d n S hn w.Q.D7.charts.beta i j) z,
    z∈A.base.source→∀v:Fin r→E4,s j (A.base z) (fun k=>fderiv ℝ A.base z (v k))=(P037PairedNative.originalCoefficientFamily x d n S hn anchor w hS hAb pos hR).E A z (s i z v))
  (hread : letI := P037OutgoingAtlas.chartedSpace x d n hn S anchor w.B;
    ∀q : Geometry.GG02.Outgoing809.actual962FullPiece x d n,∀z,
    z∈(normalized809Family x d n S hn w.Q.D7.charts.beta (.inl q)).domain→
    ∀v : Fin r→E4,localField x d S hS hAb anchor (𝓡 4)
      (P043OutgoingPhysical.oldCharts x d n hn S anchor w.B hS)
      (P043OutgoingPhysical.oldCharts_cover x d n hn S anchor w.B hS) a
      (P043RotationOutgoingCapParameter.parameter x d n hn S anchor w.B hS q) z v=
      P043RotationPhysicalCutoff.gC x d n S hn anchor w.B
        ((normalized809Family x d n S hn w.Q.D7.charts.beta (.inl q)).projection z) •
        (initialFrame S hS hAb anchor) (s (.inl q) z v))


set_option maxHeartbeats 1000000 in -- CP386 finite ordinary inverse-command budget; no reset or kernel bypass
include hread in
private def p043InverseOriginalEnergyProof (m : ℕ) (B : ℝ) (hB : 0≤B)
    (hb : ∀j k,k≤m→∀i z,z∈(D7 j).native.domain i→
      coefficientL1 (Geometry.GG37.nativeMetricFrame (D7 j).native (D8 j).metric i z)
        (P043NativeScalarJets.field (D7 j).native (D8 j).metric g k i z)≤B)
    (i : w.Q.D7.native.Chart) (z : E4) (hz : z∈w.Q.D7.native.domain i)
    (q : Geometry.GG02.Outgoing809.actual962FullPiece x d n) (j : (Aq).Chart) (y : E4)
    (hy : y∈P043GlobalOutgoingChartMetric.copyDomain x d n hn S anchor w hS q j)
    (hp : w.Q.D7.native.projection i z=(D7 (.inl q)).native.projection (0 : Fin (w.Q.D7.charts.finite.size + 1)) y) := by
  letI := CS
  let jj : J := .inl q
  letI : NormedAddCommGroup (selectedFibre x d n S hS hAb anchor hn (D7 jj) (0 : Fin (w.Q.D7.charts.finite.size + 1))) :=
    GG28Construction.selectedFibreNormed x d n S hS hAb anchor hn (D7 jj) (0 : Fin (w.Q.D7.charts.finite.size + 1))
  letI : InnerProductSpace ℝ (selectedFibre x d n S hS hAb anchor hn (D7 jj) (0 : Fin (w.Q.D7.charts.finite.size + 1))) :=
    GG28Construction.selectedFibreInner x d n S hS hAb anchor hn (D7 jj) (0 : Fin (w.Q.D7.charts.finite.size + 1))
  letI : NormedSpace ℝ (selectedFibre x d n S hS hAb anchor hn (D7 jj) (0 : Fin (w.Q.D7.charts.finite.size + 1))) :=
    (GG28Construction.selectedFibreInner x d n S hS hAb anchor hn (D7 jj) (0 : Fin (w.Q.D7.charts.finite.size + 1))).toNormedSpace
  letI : Module ℝ (selectedFibre x d n S hS hAb anchor hn (D7 jj) (0 : Fin (w.Q.D7.charts.finite.size + 1))) :=
    (GG28Construction.selectedFibreInner x d n S hS hAb anchor hn (D7 jj) (0 : Fin (w.Q.D7.charts.finite.size + 1))).toNormedSpace.toModule
  letI : MulAction ℝ (selectedFibre x d n S hS hAb anchor hn (D7 jj) (0 : Fin (w.Q.D7.charts.finite.size + 1))) :=
    (GG28Construction.selectedFibreInner x d n S hS hAb anchor hn (D7 jj) (0 : Fin (w.Q.D7.charts.finite.size + 1))).toNormedSpace.toModule.toDistribMulAction.toMulAction
  let rho := fun u=>g ((D7 jj).native.projection (0 : Fin (w.Q.D7.charts.finite.size + 1)) u)
  let U := P043GlobalOutgoingChartMetric.copyDomain x d n hn S anchor w hS q j
  have hU : IsOpen U := P043GlobalOutgoingChartMetric.copyDomain_open x d n hn S anchor w hS q j
  have ht : ContDiffOn ℝ ∞ ((P043GlobalAddedChartEnergy.addedCore x d n S hn anchor w hS hAb pos hR r s hsm hcov jj).val (0 : Fin (w.Q.D7.charts.finite.size + 1))) U := (NativeCompactCore.core_smooth (P043GlobalAddedChartEnergy.addedCore x d n S hn anchor w hS hAb pos hR r s hsm hcov jj) (0 : Fin (w.Q.D7.charts.finite.size + 1))).mono (fun _ hu=>hu.1)
  have hrho : ContDiffOn ℝ ∞ rho U := by
    have hbeta : w.Q.D7.charts.beta=w.B.D.charts.beta :=
      congrArg (fun D : GG07Data x d n S hn=>D.charts.beta) w.chart_eq
    have hsNormalized : ContDiffOn ℝ ∞
        (fun u : E4 => g ((normalized809Family x d n S hn w.Q.D7.charts.beta jj).projection u))
        (normalized809Family x d n S hn w.Q.D7.charts.beta jj).domain := by
      simpa only [hbeta,Function.comp_def] using
        P043RotationPhysicalCutoff.compact_g_smooth x d n S hn anchor w.B jj
    have hs : ContDiffOn ℝ ∞ rho ((D7 jj).native.domain (0 : Fin (w.Q.D7.charts.finite.size + 1))) :=
      hsNormalized
    exact hs.mono (fun _ hu=>hu.1)
  have hAddedRead := p043_outgoing_term% "inverse_added_value_fixed" (
    P043GlobalAddedChartEnergy.added_core_value
    x d n S hn anchor w hS hAb pos hR r s hsm (@hcov) jj)
  have hfield := p043_outgoing_term% "inverse_pointwise_original_readback" (
    fun (u : E4) (hu : u ∈ U) (v : Fin r → E4) =>
      let H := p043_outgoing_term% "inverse_point_original_added_value" (
        hAddedRead u hu.1 v)
      let hscaled := p043_outgoing_term% "inverse_literal_original_scalar_transport" (
        colour_trans_smul_of_coordinates
          (selectedCoordinates x d n S hS hAb anchor hn (D7 jj) (0 : Fin (w.Q.D7.charts.finite.size + 1)))
          (initialFrame S hS hAb anchor)
          (rho u)
          ((P043GlobalAddedChartEnergy.addedCore x d n S hn anchor w hS hAb pos hR r s hsm hcov jj).val
            (0 : Fin (w.Q.D7.charts.finite.size + 1)) u)
          v (s jj u v) H)
      p043_outgoing_term% "inverse_point_original_local_readback" (
        hscaled.trans (hread q u hu.1 v).symm))
  have hRaw := P043GlobalOutgoingChartEnergy.raw_local_energy x d n hn S hS hAb anchor w q a j
    (P043OutgoingAbstractScalarRead.scaledField
      (E := E4)
      («V» := selectedFibre x d n S hS hAb anchor hn (D7 jj) (0 : Fin (w.Q.D7.charts.finite.size + 1)))
      (r := r)
      ((P043GlobalAddedChartEnergy.addedCore x d n S hn anchor w hS hAb pos hR r s hsm hcov jj).val
        (0 : Fin (w.Q.D7.charts.finite.size + 1)))
      rho) U hU (Subset.refl _) (hrho.smul ht) hfield m y hy
  have hAdded := P043GlobalAddedChartEnergy.energy_at_added x d n S hn anchor w hS hAb pos hR
    r s hsm hcov jj m i z y hz hy.1 hp
  have hJet := nativeJetEnergy_eq_jetEnergy
    («R» := (P043GlobalAddedChartData.D29 x d n S hn anchor w hS hAb pos hR jj).tensor.ordered r)
    (CA jj) (D8 jj).metric
    (P043GlobalAddedChartEnergy.addedCore x d n S hn anchor w hS hAb pos hR r s hsm hcov jj)
    m (0 : Fin (w.Q.D7.charts.finite.size + 1)) y
  have hBase := hAdded.trans hJet
  have hBound := scalar_mul_jet_energy_bound ((CA jj).christoffel (0 : Fin (w.Q.D7.charts.finite.size + 1))) ((CA jj).coefficient (0 : Fin (w.Q.D7.charts.finite.size + 1)))
    hU ((P026LC.nativeLC_smooth (D7 jj).native (D8 jj).metric (0 : Fin (w.Q.D7.charts.finite.size + 1))).mono (fun _ hu=>hu.1))
    ((P026Connection.selectedCoefficients_smooth x d S hS hAb anchor hn (D7 jj) (0 : Fin (w.Q.D7.charts.finite.size + 1))).mono (fun _ hu=>hu.1))
    rho ((P043GlobalAddedChartEnergy.addedCore x d n S hn anchor w hS hAb pos hR r s hsm hcov jj).val (0 : Fin (w.Q.D7.charts.finite.size + 1))) hrho ht m y hy (Geometry.GG37.nativeMetricFrame (D7 jj).native (D8 jj).metric (0 : Fin (w.Q.D7.charts.finite.size + 1)) y)
    B hB (fun k hk=>hb jj k hk (0 : Fin (w.Q.D7.charts.finite.size + 1)) y hy.1)
  exact hRaw.symm.trans_le (hBound.trans_eq
    (congrArg (fun e : ℝ => (multiplierBudget 4 r m B)^2 * e) hBase.symm))


theorem at_outgoing_chart :
    p043_outgoing_whole_constant_type% (@p043InverseOriginalEnergyProof.{u}) :=
  @p043InverseOriginalEnergyProof.{u}

run_cmd do
  let privateInfo ← Lean.getConstInfo ``p043InverseOriginalEnergyProof
  let publicInfo ← Lean.getConstInfo ``at_outgoing_chart
  let publicValue ← match publicInfo with
    | .thmInfo info => pure info.value
    | _ => throwError "Original outgoing inverse energy must remain an ordinary theorem"
  unless publicInfo.type == privateInfo.type && publicInfo.levelParams == privateInfo.levelParams do
    throwError "Outgoing energy alias changed its complete proof type or universes"
  unless publicValue.consumeMData == Lean.Expr.const privateInfo.name
      (privateInfo.levelParams.map Lean.Level.param) do
    throwError "Outgoing energy alias is not the unapplied whole proof constant"
  let rec telescope : Lean.Expr → Array (Lean.Name × Lean.BinderInfo × UInt64)
    | .forallE name type body info => #[(name, info, type.hash)] ++ telescope body
    | .mdata _ body => telescope body
    | _ => #[]
  let binders := telescope publicInfo.type
  let expectedNames : Array String :=
    #["x", "d", "n", "S", "hn", "", "anchor", "w", "hS", "hAb", "pos", "hR",
      "r", "a", "s", "hsm", "hcov", "hread", "m", "B", "hB", "hb", "i", "z", "hz",
      "q", "j", "y", "hy", "hp"]
  unless binders.size == expectedNames.size && binders == telescope privateInfo.type do
    throwError "Outgoing energy changed the complete original30-argument telescope"
  for index in [:expectedNames.size] do
    let (name, info, _) := binders[index]!
    let expectedInfo := if index == 5 then Lean.BinderInfo.instImplicit else Lean.BinderInfo.default
    unless info == expectedInfo do
      throwError "Outgoing energy changed original argument explicitness"
    if index != 5 then
      unless name == Lean.Name.mkSimple expectedNames[index]! do
        throwError "Outgoing energy changed original argument name or order"
  let mut rest := publicInfo.type
  for index in [:expectedNames.size] do
    let .forallE _ type body _ := rest.consumeMData
      | throwError "Outgoing inverse energy is missing an original binder"
    if index == 5 then
      unless type.getAppFn.isConstOf ``NeZero && type.getAppArgs.size > 0 &&
          type.getAppArgs.back! == Lean.Expr.bvar 2 do
        throwError "Outgoing inverse energy changed the original NeZero n instance"
    rest := body
  pure ()

#check (fun (m : ℕ) (B : ℝ) (hB : 0≤B)
    (hb : ∀j k,k≤m→∀i z,z∈(D7 j).native.domain i→
      coefficientL1 (Geometry.GG37.nativeMetricFrame (D7 j).native (D8 j).metric i z)
        (P043NativeScalarJets.field (D7 j).native (D8 j).metric g k i z)≤B)
    (i : w.Q.D7.native.Chart) (z : E4) (hz : z∈w.Q.D7.native.domain i)
    (q : Geometry.GG02.Outgoing809.actual962FullPiece x d n) (j : (Aq).Chart) (y : E4)
    (hy : y∈P043GlobalOutgoingChartMetric.copyDomain x d n hn S anchor w hS q j)
    (hp : w.Q.D7.native.projection i z=(D7 (.inl q)).native.projection (0 : Fin (w.Q.D7.charts.finite.size + 1)) y) =>
  (at_outgoing_chart x d n S hn anchor w hS hAb pos hR
    r a s hsm (@hcov) hread m B hB hb i z hz q j y hy hp :
    letI := CS
    nativeJetEnergy Cq gq a m j
      (P043GlobalOutgoingChartMetric.coordinateChange x d n hn S anchor w hS q j y)≤
    (multiplierBudget 4 r m B)^2*nativeJetEnergy C0 w.Q.D8.metric
      (P043GlobalAddedChartEnergy.baseCore x d n S hn anchor w hS hAb pos hR r s hsm hcov) m i z))


#print axioms at_outgoing_chart
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043GlobalOutgoingInverseColumnEnergy

end
end P043GlobalOutgoingChartEnergyAssemblyPart4
