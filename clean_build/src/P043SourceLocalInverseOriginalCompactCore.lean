import P043RotationOutgoingPhysicalSource
import P043SourceLocalInverseOriginalFactoryPrefix
set_option linter.unusedSectionVars false

/-! Exact original compact-to-original preparation and core section, retained together
so its private adapters do not cross a module boundary. -/

section P043SourceLocalInverseAssemblyPart3
set_option maxErrors 1 -- P043_MINIMAL_INVERSE_INSTRUMENTATION

/-! Original helper P043RotationCompactToOriginal; exact post-import bytes follow. -/
section SourceAssemblyPart12

/-! The actual fC→full original A inverse source column on the SAME Q.
Every axis and ordinary-chart local witness is constructed by the checked
physical descent factory. The original compact cutoff supplies support. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 200000
set_option synthInstance.maxHeartbeats 120000
set_option maxRecDepth 8192
open Set Function Topology
open scoped ContDiff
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

local notation "betaEq" => w.Q.betaEq.trans (w.beta_eq.trans w.B.same_beta.symm)
local notation "FB" => P043RotationBetaTransport.family betaEq QF


p043_full_data_linearity_observe "original_column_024"
def transportedData (s : P043RotationSelectedCore.Core x d n S hS hAb anchor hn w.Q.D7
    (P026Original.ofOriginal x d n S hS hAb pos anchor hn w.Q hR).D28
    (P026Original.ofOriginal x d n S hS hAb pos anchor hn w.Q hR).D29) :
    P043RotationFullOrderedSection.Data
      (P043RotationBetaTransport.family (w.Q.betaEq.trans (w.beta_eq.trans w.B.same_beta.symm))
        (originalCoefficientFamily x d n S hn anchor w hS hAb pos hR)) 1 :=
  P043RotationBetaTransport.ordered betaEq QF (fullData x d n S hS hAb anchor hn w pos hR s)

p043_full_data_linearity_observe "original_column_025_inferred_noncap"
private def p043CompactToOriginalNoncapWholeProof :=
  @P043RotationBetaTransport.noncap.{u}
    _ _ _ _ _ _ _ betaEq QF
    (@P043RotationOriginalSource.coefficient_noncap.{u}
      x d n S hn anchor w hS hAb pos hR)

p043_full_data_linearity_observe "original_column_025_pre_public_private_layout"
run_cmd do
  let info ← Lean.getConstInfo ``p043CompactToOriginalNoncapWholeProof
  unless !info.type.hasMVar && !info.type.hasLevelMVar && !info.type.hasFVar && !info.type.hasLooseBVars do
    throwError "Pre-public inferred original type is not closed"
  unless info.levelParams.length == 1 do throwError "Changed original own universe count"
  let expected : Array String := #["x", "d", "n", "S", "hS", "hAb", "anchor", "hn", "w", "pos", "hR", "i", "j", "G", "z"]
  let mut rest := info.type
  let mut rows : Array Lean.Json := #[]
  for index in [:expected.size] do
    let .forallE name type body bi := rest.consumeMData
      | throwError "Pre-public inferred type has a missing forall or unexpected let"
    let kind := if index == expected.size - 4 || index == expected.size - 3 then Lean.BinderInfo.implicit else Lean.BinderInfo.default
    unless name == Lean.Name.mkSimple expected[index]! && bi == kind do
      throwError "Pre-public inferred type changed an original argument"
    rows := rows.push (Lean.Json.mkObj [("index", Lean.toJson index), ("name", Lean.toJson name.toString), ("binder_info", Lean.toJson (reprStr bi)), ("type_hash_not_identity_proof", Lean.toJson (toString type.hash))])
    rest := body
  unless rest.consumeMData.getAppFn.isConstOf ``Eq && rest.consumeMData.getAppArgs.size == 3 do
    throwError "Pre-public inferred type has an extra forall/let or changed equality"
  pure ()

namespace P043OriginalNoncapRawDiagnostic

private def kind : Lean.Expr → String
  | .bvar _ => "bvar"
  | .fvar _ => "fvar"
  | .mvar _ => "mvar"
  | .sort _ => "sort"
  | .const _ _ => "const"
  | .app _ _ => "app"
  | .lam _ _ _ _ => "lam"
  | .forallE _ _ _ _ => "forall"
  | .letE _ _ _ _ _ => "let"
  | .lit _ => "lit"
  | .mdata _ _ => "mdata"
  | .proj _ _ _ => "proj"

private def atom (e : Lean.Expr) : Lean.Json :=
  let fields : List (String × Lean.Json) := match e with
    | .bvar i => [("debruijn_index", Lean.toJson i)]
    | .fvar id => [("fvar_id", Lean.toJson id.name.toString)]
    | .mvar id => [("mvar_id", Lean.toJson id.name.toString)]
    | .sort l => [("literal_level", Lean.toJson (reprStr l))]
    | .const n ls => [("constant_name", Lean.toJson n.toString),
        ("literal_levels", Lean.toJson (ls.map reprStr))]
    | .lam n _ _ bi | .forallE n _ _ bi =>
        [("binder_name", Lean.toJson n.toString), ("binder_info", Lean.toJson (reprStr bi))]
    | .letE n _ _ _ nondep => [("binder_name", Lean.toJson n.toString),
        ("nondependent", Lean.toJson nondep)]
    | .lit l => [("literal", Lean.toJson (reprStr l))]
    | .proj n i _ => [("structure_name", Lean.toJson n.toString), ("field_index", Lean.toJson i)]
    | .mdata _ _ => [("metadata_wrapper_present", Lean.toJson true),
        ("metadata_payload_not_serialized", Lean.toJson true)]
    | .app _ _ => []
  Lean.Json.mkObj (("kind", Lean.toJson (kind e)) :: fields)

private def outline (e : Lean.Expr) : Lean.Json := Id.run do
  let mut cursor := e
  let mut args : Array Lean.Expr := #[]
  let mut metadataWrappers := 0
  let mut stopped := false
  for _ in [:64] do
    match cursor with
    | .app fn arg =>
      args := args.push arg
      cursor := fn
    | .mdata _ body =>
      metadataWrappers := metadataWrappers + 1
      cursor := body
    | _ =>
      stopped := true
      break
  return Lean.Json.mkObj [
    ("raw_node", atom e), ("head_after_only_app_and_mdata_descent", atom cursor),
    ("argument_count_within_bound", Lean.toJson args.size),
    ("head_metadata_wrappers", Lean.toJson metadataWrappers),
    ("head_scan_complete", Lean.toJson stopped),
    ("argument_raw_roots", Lean.Json.arr (args.reverse.map atom))]

private def telescope (e : Lean.Expr) : Lean.Json := Id.run do
  let mut rest := e
  let mut rows : Array Lean.Json := #[]
  let mut stopped := false
  for index in [:64] do
    match rest with
    | .forallE name type body bi =>
      rows := rows.push (Lean.Json.mkObj [("index", Lean.toJson index),
        ("kind", Lean.toJson "forall"), ("name", Lean.toJson name.toString),
        ("binder_info", Lean.toJson (reprStr bi)), ("domain_outline", outline type)])
      rest := body
    | .letE name type value body nondep =>
      rows := rows.push (Lean.Json.mkObj [("index", Lean.toJson index),
        ("kind", Lean.toJson "let_without_substitution"), ("name", Lean.toJson name.toString),
        ("nondependent", Lean.toJson nondep), ("type_outline", outline type),
        ("value_outline", outline value)])
      rest := body
    | .mdata _ body =>
      rows := rows.push (Lean.Json.mkObj [("index", Lean.toJson index),
        ("kind", Lean.toJson "mdata_without_reduction")])
      rest := body
    | _ =>
      stopped := true
      break
  return Lean.Json.mkObj [("rows", Lean.Json.arr rows),
    ("scan_complete", Lean.toJson stopped), ("remaining_expression", outline rest)]

private def flags (e : Lean.Expr) : Lean.Json := Lean.Json.mkObj [
  ("has_term_mvar", Lean.toJson e.hasMVar), ("has_level_mvar", Lean.toJson e.hasLevelMVar),
  ("has_fvar", Lean.toJson e.hasFVar), ("has_loose_bvar_at_root", Lean.toJson e.hasLooseBVars),
  ("cached_hash_not_identity_proof", Lean.toJson (toString e.hash))]

def compareRaw (left right : Lean.Expr) : Lean.Json := Id.run do
  let mut queue : Array (String × Nat × Lean.Expr × Lean.Expr) := #[ ("type", 0, left, right) ]
  let mut next := 0
  let mut depthCuts := 0
  let mut metadataPairs := 0
  let mut differences : Array Lean.Json := #[]
  while next < queue.size && next < 20000 && differences.size < 64 do
    let (path, depth, lhs, rhs) := queue[next]!
    next := next + 1
    if depth > 128 then
      depthCuts := depthCuts + 1
      continue
    let mut reason : Option String := none
    let mut extra : Array (String × Lean.Expr × Lean.Expr) := #[]
    match lhs, rhs with
    | .bvar a, .bvar b =>
      if a != b then reason := some "debruijn_index"
    | .fvar a, .fvar b =>
      if a != b then reason := some "free_variable_id"
    | .mvar a, .mvar b =>
      if a != b then reason := some "metavariable_id"
    | .sort a, .sort b =>
      if a != b then reason := some "literal_universe_level"
    | .const a als, .const b bls =>
      if a != b then reason := some "constant_name"
      else if als != bls then reason := some "constant_literal_universe_applications"
    | .app af aa, .app bf ba =>
      extra := #[ (".app.fn", af, bf), (".app.arg", aa, ba) ]
    | .lam an aty ab ai, .lam bn bty bb bi
    | .forallE an aty ab ai, .forallE bn bty bb bi =>
      if ai != bi then reason := some "binder_kind"
      else if an != bn then reason := some "binder_name_alpha_annotation"
      extra := #[ (".binder.domain", aty, bty), (".binder.body", ab, bb) ]
    | .letE an aty av ab ax, .letE bn bty bv bb bx =>
      if ax != bx then reason := some "let_nondependent_flag"
      else if an != bn then reason := some "let_binder_name_alpha_annotation"
      extra := #[ (".let.type", aty, bty), (".let.value", av, bv), (".let.body", ab, bb) ]
    | .lit a, .lit b =>
      if a != b then reason := some "literal_value"
    | .mdata _ ab, .mdata _ bb =>
      metadataPairs := metadataPairs + 1
      extra := #[ (".both_mdata.body", ab, bb) ]
    | .mdata _ ab, b =>
      reason := some "left_only_metadata_wrapper"
      extra := #[ (".left_mdata.body", ab, b) ]
    | a, .mdata _ bb =>
      reason := some "right_only_metadata_wrapper"
      extra := #[ (".right_mdata.body", a, bb) ]
    | .proj an ai ab, .proj bn bi bb =>
      if an != bn || ai != bi then reason := some "structure_projection_name_or_index"
      extra := #[ (".projection.body", ab, bb) ]
    | _, _ => reason := some "different_expression_constructors"
    if let some why := reason then
      differences := differences.push (Lean.Json.mkObj [("path", Lean.toJson path),
        ("depth", Lean.toJson depth), ("difference_kind", Lean.toJson why),
        ("left", outline lhs), ("right", outline rhs)])
    for (suffix, a, b) in extra do
      queue := queue.push (path ++ suffix, depth + 1, a, b)
  return Lean.Json.mkObj [
    ("left_flags", flags left), ("right_flags", flags right),
    ("left_original_telescope", telescope left), ("right_original_telescope", telescope right),
    ("breadth_first_pairs_visited", Lean.toJson next),
    ("pairs_queued", Lean.toJson queue.size), ("depth_cuts", Lean.toJson depthCuts),
    ("both_metadata_wrapper_pairs", Lean.toJson metadataPairs),
    ("metadata_payloads_compared", Lean.toJson false),
    ("structural_traversal_complete_within_bounds", Lean.toJson (next == queue.size && depthCuts == 0)),
    ("maximum_pairs", Lean.toJson (20000 : Nat)), ("maximum_depth", Lean.toJson (128 : Nat)),
    ("maximum_difference_rows", Lean.toJson (64 : Nat)),
    ("differences", Lean.Json.arr differences),
    ("no_whole_expression_native_equality", Lean.toJson true),
    ("no_isDefEq_whnf_unfolding_mvar_instantiation_or_target_change", Lean.toJson true),
    ("observation_only_never_a_type_equivalence_or_proof_pass", Lean.toJson true)]

end P043OriginalNoncapRawDiagnostic

p043_full_data_linearity_observe "original_column_025"
theorem noncap :
    ∀ (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
      (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
      (hAb : EndpointIndexContracts.AbelianBoundary S) (anchor : Circle) (hn : 0<n)
      (w : Paired x d n S hn anchor) (pos : PositiveNormalConvention S)
      (hR : ReductionEndCondition S.bundle S.normalReduction)
      {i j : P026NoncapBundle.Index x d n S}
      (A : Arrow x d n S hn w.B.D.charts.beta (.inr (.inr i)) (.inr (.inr j))) (z : E4),
      (P043RotationBetaTransport.family
        (w.Q.betaEq.trans (w.beta_eq.trans w.B.same_beta.symm))
        (originalCoefficientFamily x d n S hn anchor w hS hAb pos hR)).E A z =
        A.noncap.transition z := by
  run_tac do
    let goal ← Lean.Elab.Tactic.getMainGoal
    let targetType ← goal.getType
    let privateInfo ← Lean.getConstInfo ``p043CompactToOriginalNoncapWholeProof
    let comparison := P043OriginalNoncapRawDiagnostic.compareRaw targetType privateInfo.type
    pure ()
  exact @p043CompactToOriginalNoncapWholeProof.{u}

p043_full_data_linearity_observe "original_column_025_actual_full15_guard"
run_cmd do
  let privateInfo ← Lean.getConstInfo ``p043CompactToOriginalNoncapWholeProof
  let publicInfo ← Lean.getConstInfo ``noncap
  let .defnInfo privateDefinition := privateInfo
    | throwError "Expected the ordinary inferred private definition"
  let .thmInfo publicTheorem := publicInfo
    | throwError "Expected the original public theorem"
  unless privateInfo.levelParams.length == 1 && publicInfo.levelParams == privateInfo.levelParams do
    throwError "Changed original universe parameters"
  unless publicTheorem.value.consumeMData == Lean.mkConst privateInfo.name (privateInfo.levelParams.map Lean.Level.param) do
    throwError "Public proof is not the exact unapplied private constant"
  for info in #[privateInfo, publicInfo] do
    unless !info.type.hasMVar && !info.type.hasLevelMVar && !info.type.hasFVar && !info.type.hasLooseBVars do
      throwError "Original full type is not closed"
    let expectedNames : Array String := #["x", "d", "n", "S", "hS", "hAb", "anchor", "hn", "w", "pos", "hR", "i", "j", "A", "z"]
    let mut rest := info.type
    let mut actual : Array Lean.Json := #[]
    for index in [:expectedNames.size] do
      let .forallE name type body bi := rest.consumeMData
        | throwError "Missing original argument"
      let expectedKind := if index == expectedNames.size - 4 || index == expectedNames.size - 3 then Lean.BinderInfo.implicit else Lean.BinderInfo.default
      unless bi == expectedKind do throwError "Changed original argument kind or added an unused instance"
      let wanted := if info.name == privateInfo.name && index == expectedNames.size - 2 then "G" else expectedNames[index]!
      unless name == Lean.Name.mkSimple wanted do throwError "Changed original argument name/order"
      actual := actual.push (Lean.Json.mkObj [("index", Lean.toJson index), ("name", Lean.toJson name.toString), ("binder_info", Lean.toJson (reprStr bi)), ("type_hash_not_identity_proof", Lean.toJson (toString type.hash))])
      rest := body
    unless rest.consumeMData.getAppFn.isConstOf ``Eq && rest.consumeMData.getAppArgs.size == 3 do
      throwError "Unexpected additional forall or let before original equality"
    pure ()

-- CP498_BOUNDED_FACTORY_DIAGNOSTIC_BEGIN
namespace P043OriginalFactoryRawDiagnostic

private def brief (e : Lean.Expr) : Lean.Json := Lean.Json.mkObj [
  ("head", Lean.toJson (e.consumeMData.getAppFn.constName?.map Lean.Name.toString)),
  ("app_arity", Lean.toJson e.consumeMData.getAppArgs.size),
  ("has_fvar", Lean.toJson e.hasFVar), ("has_mvar", Lean.toJson e.hasMVar),
  ("has_level_mvar", Lean.toJson e.hasLevelMVar),
  ("has_loose_bvar", Lean.toJson e.hasLooseBVars),
  ("cached_hash_not_identity_proof", Lean.toJson (toString e.hash))]

private def assignmentSnapshot (snapshot : Lean.MetavarContext) (roots : Array Lean.Expr) : Lean.Json := Id.run do
  let mut pending := roots
  let mut next := 0
  let mut seen : Lean.ExprStructMap Bool := {}
  let mut terms : Array Lean.Json := #[]
  let mut termNames : Array Lean.Name := #[]
  let mut levels : Array Lean.Level := #[]
  while next < pending.size && next < 20000 do
    let e := pending[next]!
    next := next + 1
    if seen.contains e then continue
    seen := seen.insert e true
    match e with
    | .mvar id =>
      unless termNames.contains id.name do
        termNames := termNames.push id.name
        let assigned := snapshot.getExprAssignmentCore? id
        let delayed := snapshot.getDelayedMVarAssignmentCore? id
        terms := terms.push (Lean.Json.mkObj [
          ("id", Lean.toJson id.name.toString),
          ("direct_assignment_present", Lean.toJson assigned.isSome),
          ("delayed_assignment_present", Lean.toJson delayed.isSome),
          ("direct_assigned_raw_root", (assigned.map brief).getD Lean.Json.null),
          ("direct_assigned_snapshot_resolved_root", (assigned.map (fun value =>
            brief (Lean.instantiateMVarsCore snapshot value).1)).getD Lean.Json.null)])
    | .sort level => unless levels.contains level do levels := levels.push level
    | .const _ actualLevels =>
      for level in actualLevels do
        unless levels.contains level do levels := levels.push level
    | .app fn arg => pending := pending.push fn |>.push arg
    | .lam _ domain body _ | .forallE _ domain body _ => pending := pending.push domain |>.push body
    | .letE _ domain value body _ => pending := pending.push domain |>.push value |>.push body
    | .mdata _ body | .proj _ _ body => pending := pending.push body
    | _ => pure ()
  let mut levelNext := 0
  let mut levelRows : Array Lean.Json := #[]
  while levelNext < levels.size && levelNext < 4096 do
    let level := levels[levelNext]!
    levelNext := levelNext + 1
    match level with
    | .mvar id =>
      let assigned := snapshot.lAssignment.find? id
      levelRows := levelRows.push (Lean.Json.mkObj [
        ("id", Lean.toJson id.name.toString),
        ("direct_assignment_present", Lean.toJson assigned.isSome),
        ("direct_assigned_level", (assigned.map (fun value => Lean.toJson (reprStr value))).getD Lean.Json.null),
        ("snapshot_resolved_sort", brief (Lean.instantiateMVarsCore snapshot (.sort level)).1)])
    | .succ value => unless levels.contains value do levels := levels.push value
    | .max lhs rhs | .imax lhs rhs =>
      unless levels.contains lhs do levels := levels.push lhs
      unless levels.contains rhs do levels := levels.push rhs
    | _ => pure ()
  return Lean.Json.mkObj [
    ("term_rows", Lean.Json.arr terms), ("level_rows", Lean.Json.arr levelRows),
    ("expression_nodes_visited", Lean.toJson next),
    ("expression_traversal_complete_within_20000", Lean.toJson (next == pending.size)),
    ("levels_visited", Lean.toJson levelNext),
    ("level_traversal_complete_within_4096", Lean.toJson (levelNext == levels.size)),
    ("only_captured_context_read_no_live_assignment", Lean.toJson true)]

private def layout (info : Lean.ConstantInfo) : Lean.Json := Id.run do
  let mut rest := info.type
  let mut rows : Array Lean.Json := #[]
  for index in [:64] do
    match rest with
    | .forallE name domain body bi =>
      rows := rows.push (Lean.Json.mkObj [("index", Lean.toJson index),
        ("name", Lean.toJson name.toString), ("kind", Lean.toJson (reprStr bi)),
        ("domain", brief domain)])
      rest := body
    | _ => break
  return Lean.Json.mkObj [("name", Lean.toJson info.name.toString),
    ("own_universes", Lean.toJson (info.levelParams.map Lean.Name.toString)),
    ("foralls", Lean.Json.arr rows), ("remaining_raw_root", brief rest),
    ("trailing_let_present", Lean.toJson (match rest with | .letE .. => true | _ => false))]

private def applicationType (value : Lean.Expr) : Lean.CoreM Lean.Expr := do
  let .const name levels := value.consumeMData.getAppFn
    | throwError "Diagnostic application has no literal constant head"
  let info ← Lean.getConstInfo name
  unless info.levelParams.length == levels.length do
    throwError "Diagnostic constant universe arity is unsupported"
  let mut rest := info.type.instantiateLevelParams info.levelParams levels
  for arg in value.consumeMData.getAppArgs do
    let .forallE _ _ body _ := rest.consumeMData
      | throwError "Diagnostic application requires non-forall reduction"
    rest := body.instantiate1 arg
  return rest

private def findProjection (tree : Lean.Expr) (projection : Lean.Name)
    (arity : Nat) (w : Lean.FVarId) : Except String (Lean.Expr × Nat) := Id.run do
  let mut pending : Array Lean.Expr := #[tree]
  let mut next := 0
  let mut seen : Lean.ExprStructMap Bool := {}
  while next < pending.size && next < 20000 do
    let e := pending[next]!
    next := next + 1
    if seen.contains e then continue
    seen := seen.insert e true
    let args := e.getAppArgs
    if e.getAppFn.isConstOf projection && args.size == arity && arity > 0 then
      match args[arity - 1]! with
      | .fvar actual => if actual == w then return .ok (e, next)
      | _ => pure ()
    match e with
    | .app fn arg => pending := pending.push fn |>.push arg
    | .lam _ domain body _ | .forallE _ domain body _ =>
      pending := pending.push domain |>.push body
    | .letE _ domain value body _ => pending := pending.push domain |>.push value |>.push body
    | .mdata _ body | .proj _ _ body => pending := pending.push body
    | _ => pure ()
  return .error "No complete original projection application was found within 20000 raw DAG nodes"

private def inspect (factoryName transportedName fullDataName dataName familyName projectionName : Lean.Name)
    : Lean.Elab.Tactic.TacticM Lean.Json := do
  let snapshot ← Lean.MonadMCtx.getMCtx
  let resolveSnapshot := fun (value : Lean.Expr) => (Lean.instantiateMVarsCore snapshot value).1
  let compareAssigned := fun (lhs rhs : Lean.Expr) => P043OriginalNoncapRawDiagnostic.compareRaw
    (resolveSnapshot lhs) (resolveSnapshot rhs)
  let dataDecl ← Lean.Meta.getLocalDeclFromUserName `originalData
  let noncapDecl ← Lean.Meta.getLocalDeclFromUserName `originalNoncap
  let rDecl ← Lean.Meta.getLocalDeclFromUserName `R
  let wDecl ← Lean.Meta.getLocalDeclFromUserName `w
  let some dataValue := dataDecl.value? true
    | throwError "Diagnostic originalData is not the unchanged original local let"
  unless dataValue.consumeMData.getAppFn.isConstOf transportedName do
    throwError "Diagnostic originalData value does not have its actual original transportedData supplier head"
  let dataType ← applicationType dataValue
  let dataArgs := dataType.consumeMData.getAppArgs
  unless dataType.consumeMData.getAppFn.isConstOf dataName && dataArgs.size == 8 do
    throwError "Diagnostic instantiated transportedData declared result is not the literal original eight-argument Data application"
  let familyExpr := dataArgs[6]!
  unless familyExpr.consumeMData.getAppFn.isConstOf familyName && familyExpr.consumeMData.getAppArgs.size == 9 do
    throwError "Diagnostic Data family is not the literal original nine-argument beta transport"
  let projectionInfo ← Lean.getConstInfo projectionName
  let mut projectionType := projectionInfo.type
  let mut projectionArity := 0
  for _ in [:64] do
    match projectionType.consumeMData with
    | .forallE _ _ body _ =>
      projectionArity := projectionArity + 1
      projectionType := body
    | _ => break
  let (bExpr, visited) ← match findProjection familyExpr projectionName projectionArity wDecl.fvarId with
    | .ok result => pure result
    | .error reason => throwError "{reason}"
  let bType ← applicationType bExpr
  let familyType ← applicationType familyExpr
  let factoryInfo ← Lean.getConstInfo factoryName
  unless factoryInfo.levelParams == [`u] do
    throwError "Diagnostic original factory does not have the previously observed single own universe u"
  let mut args : Array Lean.Expr := #[]
  for name in #[`x, `d, `n, `S, `hn, `anchor] do
    args := args.push (Lean.mkFVar (← Lean.Meta.getLocalDeclFromUserName name).fvarId)
  args := args ++ #[bExpr, familyExpr, dataArgs[7]!, Lean.mkFVar dataDecl.fvarId,
    Lean.mkFVar noncapDecl.fvarId, Lean.mkFVar rDecl.fvarId]
  let mut rest := factoryInfo.type.instantiateLevelParams factoryInfo.levelParams [.param `u]
  let mut rows : Array Lean.Json := #[]
  for index in [:args.size] do
    let .forallE name domain body bi := rest.consumeMData
      | throwError "Diagnostic factory is not the actual original twelve-forall telescope"
    let actualType? : Option Lean.Expr :=
      if index == 6 then some bType else if index == 7 then some familyType
      else if index == 9 then some dataDecl.type else if index == 10 then some noncapDecl.type
      else if index == 11 then some rDecl.type else none
    let comparison := actualType?.map (P043OriginalNoncapRawDiagnostic.compareRaw domain)
    rows := rows.push (Lean.Json.mkObj [("index", Lean.toJson index),
      ("actual_factory_binder", Lean.toJson name.toString), ("kind", Lean.toJson (reprStr bi)),
      ("argument_raw_root", brief args[index]!), ("expected_domain_raw_root", brief domain),
      ("expected_vs_observed_argument_type", comparison.getD Lean.Json.null),
      ("assigned_snapshot_expected_vs_observed_argument_type",
        (actualType?.map (compareAssigned domain)).getD Lean.Json.null)])
    rest := body.instantiate1 args[index]!
  let goalType ← (← Lean.Elab.Tactic.getMainGoal).getType
  let transportedInfo ← Lean.getConstInfo transportedName
  let fullDataInfo ← Lean.getConstInfo fullDataName
  return Lean.Json.mkObj [
    ("kind", Lean.toJson "BOUNDED_RAW_FACTORY_APPLICATION_VIEW_NOT_ELABORATED_FACTORY_TERM"),
    ("actual_stored_layouts", Lean.Json.arr #[layout factoryInfo, layout transportedInfo,
      layout fullDataInfo, layout projectionInfo]),
    ("factory_argument_rows", Lean.Json.arr rows),
    ("factory_result_vs_original_goal", P043OriginalNoncapRawDiagnostic.compareRaw rest goalType),
    ("assigned_snapshot_factory_result_vs_original_goal", compareAssigned rest goalType),
    ("assigned_state_of_observed_argument_roots", assignmentSnapshot snapshot
      (args ++ #[dataDecl.type, noncapDecl.type, rDecl.type, dataValue, dataType, rest, goalType])),
    ("assigned_snapshot_local_originalData_type", brief (resolveSnapshot dataDecl.type)),
    ("assigned_snapshot_local_originalNoncap_type", brief (resolveSnapshot noncapDecl.type)),
    ("B_origin", Lean.toJson "Existing complete actual PairedShape.B projection subexpression ending in original w fvar; arity read from its stored telescope and occurrence levels preserved"),
    ("B_search_raw_nodes_visited", Lean.toJson visited),
    ("FB_and_rank_origin", Lean.toJson "Existing originalData let value instantiated through the actual stored transportedData forall telescope, then its declared Data result arguments6 and7; not the unfinished factory elaborator output"),
    ("first_six_and_last_three_argument_origins", Lean.toJson "Original local fvars x,d,n,S,hn,anchor,originalData,originalNoncap,R"),
    ("producer_declared_result_vs_actual_local_type", P043OriginalNoncapRawDiagnostic.compareRaw dataType dataDecl.type),
    ("assigned_snapshot_producer_declared_result_vs_actual_local_type", compareAssigned dataType dataDecl.type),
    ("raw_local_originalData_type", brief dataDecl.type),
    ("raw_local_originalData_value", ((dataDecl.value? true).map brief).getD Lean.Json.null),
    ("raw_local_originalNoncap_type", brief noncapDecl.type),
    ("raw_local_originalNoncap_value", ((noncapDecl.value? true).map brief).getD Lean.Json.null),
    ("no_elabTerm_inferType_whnf_isDefEq_unfolding_or_mvar_assignment", Lean.toJson true),
    ("only_read_existing_Expr_and_instantiate_known_forall_and_universe_parameters", Lean.toJson true),
    ("assigned_view_uses_pure_instantiateMVarsCore_on_captured_snapshot_only", Lean.toJson true),
    ("returned_context_is_discarded_never_committed_to_live_tactic_state", Lean.toJson true),
    ("formal_pass", Lean.toJson false)]

def observe (factoryName transportedName fullDataName dataName familyName projectionName : Lean.Name)
    : Lean.Elab.Tactic.TacticM Unit := Lean.Elab.Tactic.withMainContext do
  let report ← try
      inspect factoryName transportedName fullDataName dataName familyName projectionName
    catch error =>
      pure (Lean.Json.mkObj [("kind", Lean.toJson "DIAGNOSTIC_UNSUPPORTED_RAW_SHAPE"),
        ("reason", Lean.toJson (← error.toMessageData.toString)),
        ("ordinary_original_exact_still_runs_unchanged", Lean.toJson true),
        ("formal_pass", Lean.toJson false)])
  pure ()

end P043OriginalFactoryRawDiagnostic

-- CP498_BOUNDED_FACTORY_DIAGNOSTIC_END

p043_full_data_linearity_observe "original_column_026_factory_layout"
run_cmd do
  let info ← Lean.getConstInfo ``P043RotationTensorInverseFactory.core
  let .defnInfo _ := info | throwError "The original inverse factory core is not a definition"
  unless !info.type.hasMVar && !info.type.hasLevelMVar && !info.type.hasFVar && !info.type.hasLooseBVars do
    throwError "The original factory type is not closed"
  let expected : Array String := #["x", "d", "n", "S", "hn", "anchor", "B", "D", "r", "s", "hD", "R"]
  let mut rest := info.type
  let mut binders : Array Lean.Json := #[]
  for index in [:expected.size] do
    let .forallE name domain codomain bi := rest.consumeMData
      | throwError "Missing original factory argument"
    let wantedKind := if index == 8 then Lean.BinderInfo.implicit else Lean.BinderInfo.default
    unless name == Lean.Name.mkSimple expected[index]! && bi == wantedKind do
      throwError "The source-derived original factory argument order/kind was not confirmed"
    binders := binders.push (Lean.Json.mkObj [("index", Lean.toJson index), ("name", Lean.toJson name.toString), ("binder_info", Lean.toJson (reprStr bi)), ("domain_hash_not_identity_proof", Lean.toJson (toString domain.hash))])
    rest := codomain
  let mut trailingLets : Array String := #[]
  for _ in [:16] do
    match rest.consumeMData with
    | .letE name _ value codomain _ =>
      trailingLets := trailingLets.push name.toString
      rest := codomain.instantiate1 value
    | _ => break
  pure ()
  unless info.levelParams.length == 1 && trailingLets.isEmpty do
    throwError "Unexpected original factory universe or trailing let layout"
  match rest.consumeMData with
  | .forallE .. => throwError "Unexpected additional original factory argument"
  | _ => pure ()

p043_full_data_linearity_observe "original_column_026_data_identity"
private abbrev p043OriginalFactoryDataIdentity
    (inputData : P043RotationFullOrderedSection.Data
      (P043RotationBetaTransport.family
        (w.Q.betaEq.trans (w.beta_eq.trans w.B.same_beta.symm))
        (originalCoefficientFamily x d n S hn anchor w hS hAb pos hR)) 1) :
    @P043RotationFullOrderedSection.Data.{u} x d n S hn w.B.D.charts.beta
      (P043RotationBetaTransport.family
        (w.Q.betaEq.trans (w.beta_eq.trans w.B.same_beta.symm))
        (originalCoefficientFamily x d n S hn anchor w hS hAb pos hR)) 1 := by
  exact inputData

-- CP504: read the original hD type and original supplier application from
-- already checked declarations. The following ordinary theorem is kernel-checked.
namespace P043OriginalFactoryBoundaryType

private def readBoundary (factoryName dataIdentityName dataName familyName
    projectionName coefficientName : Lean.Name) (recordType : Bool)
    : Lean.Elab.Term.TermElabM (Lean.Expr × Array Lean.Expr × Array Lean.Expr) := do
  let contextNames : Array Lean.Name :=
    #[`x, `d, `n, `S, `hS, `hAb, `anchor, `hn, `w, `pos, `hR]
  let snapshot ← Lean.MonadMCtx.getMCtx
  let resolveExisting := fun (e : Lean.Expr) => (Lean.instantiateMVarsCore snapshot e).1
  let mut contextArgs : Array Lean.Expr := #[]
  for name in contextNames do
    contextArgs := contextArgs.push (Lean.mkFVar (← Lean.Meta.getLocalDeclFromUserName name).fvarId)
  contextArgs := contextArgs.map resolveExisting
  for arg in contextArgs do
    unless arg.isFVar && !arg.hasMVar && !arg.hasLevelMVar && !arg.hasLooseBVars do
      throwError "Factory predicate context is not the eleven original resolved local parameters"

  let dataInfo ← Lean.getConstInfo dataIdentityName
  let .defnInfo dataDefinition := dataInfo
    | throwError "Factory predicate supplier is not the ordinary checked Data identity"
  unless dataInfo.levelParams == [`u] && !dataInfo.type.hasFVar &&
      !dataInfo.type.hasMVar && !dataInfo.type.hasLevelMVar && !dataInfo.type.hasLooseBVars &&
      !dataDefinition.value.hasFVar && !dataDefinition.value.hasMVar &&
      !dataDefinition.value.hasLevelMVar && !dataDefinition.value.hasLooseBVars do
    throwError "Factory predicate Data identity closed type/value or universe changed"
  let mut dataType := dataInfo.type.instantiateLevelParams dataInfo.levelParams [.param `u]
  let mut dataBody := dataDefinition.value
  for index in [:contextNames.size] do
    let .forallE name _ body bi := dataType.consumeMData
      | throwError "Factory predicate Data identity lost an original context forall"
    let .lam bodyName _ bodyRest bodyKind := dataBody.consumeMData
      | throwError "Factory predicate Data identity lost an original context lambda"
    unless name == contextNames[index]! && bi == .default &&
        bodyName == name && bodyKind == .default do
      throwError "Factory predicate Data identity context names/order/kinds changed"
    dataType := body.instantiate1 contextArgs[index]!
    dataBody := bodyRest
  let .forallE inputName _ dataOutput inputKind := dataType.consumeMData
    | throwError "Factory predicate Data identity lost its sole explicit input"
  let .lam bodyInputName _ bodyResult bodyInputKind := dataBody.consumeMData
    | throwError "Factory predicate Data identity body lost its sole input"
  unless inputName == `inputData && inputKind == .default &&
      bodyInputName == inputName && bodyInputKind == .default &&
      bodyResult.consumeMData == Lean.Expr.bvar 0 && !dataOutput.hasLooseBVars do
    throwError "Factory predicate Data supplier is not the checked input identity with input-independent output"
  let dataOutput := resolveExisting dataOutput
  let dataArgs := dataOutput.consumeMData.getAppArgs
  unless dataOutput.consumeMData.getAppFn.isConstOf dataName && dataArgs.size == 8 &&
      !dataOutput.hasMVar && !dataOutput.hasLevelMVar && !dataOutput.hasLooseBVars do
    throwError "Factory predicate Data output is not the resolved original eight-argument Data type"
  let domainContext := #[contextArgs[0]!, contextArgs[1]!, contextArgs[2]!,
    contextArgs[3]!, contextArgs[7]!]
  for index in [:domainContext.size] do
    unless dataArgs[index]! == domainContext[index]! do
      throwError "Factory predicate Data output changed x/d/n/S/hn"
  let one := Lean.Expr.lit (Lean.Literal.natVal 1)
  let expectedRank := Lean.mkApp3 (Lean.mkConst ``OfNat.ofNat [.zero])
    (Lean.mkConst ``Nat) one (Lean.mkApp (Lean.mkConst ``instOfNatNat) one)
  unless dataArgs[7]! == expectedRank do
    throwError "Factory predicate Data output changed the exact original OfNat.ofNat Nat one instance expression"
  let family := dataArgs[6]!
  let familyArgs := family.consumeMData.getAppArgs
  unless family.consumeMData.getAppFn.isConstOf familyName && familyArgs.size == 9 do
    throwError "Factory predicate family is not the original nine-argument beta transport"
  for index in [:domainContext.size] do
    unless familyArgs[index]! == domainContext[index]! do
      throwError "Factory predicate beta transport changed x/d/n/S/hn"
  unless familyArgs[6]! == dataArgs[5]! &&
      familyArgs[7]!.consumeMData.getAppFn.isConstOf ``Eq.trans &&
      familyArgs[7]!.consumeMData.getAppArgs.size == 6 do
    throwError "Factory predicate beta transport lost the exact Data beta or original Eq.trans proof head"
  let coefficientArgs := #[contextArgs[0]!, contextArgs[1]!, contextArgs[2]!,
    contextArgs[3]!, contextArgs[7]!, contextArgs[6]!, contextArgs[8]!,
    contextArgs[4]!, contextArgs[5]!, contextArgs[9]!, contextArgs[10]!]
  unless familyArgs[8]! == Lean.mkAppN (Lean.mkConst coefficientName [.param `u]) coefficientArgs do
    throwError "Factory predicate changed the exact original coefficient-family supplier and arguments"

  -- Read the existing B projection from the explicit Data beta, never rebuild it.
  let projectionInfo ← Lean.getConstInfo projectionName
  let mut projectionType := projectionInfo.type
  for _ in [:9] do
    let .forallE _ _ body _ := projectionType.consumeMData
      | throwError "Original B projection lost an argument"
    projectionType := body
  match projectionType.consumeMData with
  | .forallE .. | .letE .. => throwError "Original B projection changed its fixed nine-argument shape"
  | _ => pure ()
  let mut pending : Array Lean.Expr := #[dataArgs[5]!]
  let mut next := 0
  let mut seen : Lean.ExprStructMap Bool := {}
  let mut foundB : Option Lean.Expr := none
  while next < pending.size && next < 20000 do
    let e := pending[next]!
    next := next + 1
    if seen.contains e then continue
    seen := seen.insert e true
    let args := e.getAppArgs
    if e.getAppFn.isConstOf projectionName && args.size == 9 && args[8]! == contextArgs[8]! then
      match foundB with
      | none => foundB := some e
      | some prior => unless prior == e do
          throwError "Explicit original Data beta contains inconsistent B projection occurrences"
    match e with
    | .app fn arg => pending := pending.push fn |>.push arg
    | .lam _ domain body _ | .forallE _ domain body _ =>
      pending := pending.push domain |>.push body
    | .letE _ domain value body _ => pending := pending.push domain |>.push value |>.push body
    | .mdata _ body | .proj _ _ body => pending := pending.push body
    | _ => pure ()
  unless next == pending.size do
    throwError "Original B projection raw search exceeded its disclosed 20000-node bound"
  let some originalB := foundB
    | throwError "Explicit Data beta lost its original named B projection ending in w"

  let factoryInfo ← Lean.getConstInfo factoryName
  let .defnInfo factoryDefinition := factoryInfo
    | throwError "Factory predicate source is not the original ordinary factory definition"
  unless factoryInfo.levelParams == [`u] && !factoryInfo.type.hasFVar &&
      !factoryInfo.type.hasMVar && !factoryInfo.type.hasLevelMVar && !factoryInfo.type.hasLooseBVars &&
      !factoryDefinition.value.hasFVar && !factoryDefinition.value.hasMVar &&
      !factoryDefinition.value.hasLevelMVar && !factoryDefinition.value.hasLooseBVars do
    throwError "Factory predicate source factory closed type/value or own universe changed"
  let factoryNames : Array Lean.Name := #[`x, `d, `n, `S, `hn, `anchor, `B, `D, `r, `s, `hD, `R]
  let mut layout := factoryInfo.type
  for index in [:factoryNames.size] do
    let .forallE name _ body kind := layout.consumeMData
      | throwError "Factory predicate source lost an original factory forall"
    let expectedKind := if index == 8 then Lean.BinderInfo.implicit else .default
    unless name == factoryNames[index]! && kind == expectedKind do
      throwError "Factory predicate source changed original twelve-binder names/order/kinds"
    layout := body
  match layout.consumeMData with
  | .forallE .. | .letE .. => throwError "Factory predicate source added a factory argument or trailing type let"
  | _ => pure ()
  let args := #[contextArgs[0]!, contextArgs[1]!, contextArgs[2]!, contextArgs[3]!,
    contextArgs[7]!, contextArgs[6]!, originalB, family, dataArgs[7]!]
  let mut factoryType := factoryInfo.type.instantiateLevelParams factoryInfo.levelParams [.param `u]
  for arg in args do
    let .forallE _ _ body _ := factoryType.consumeMData
      | throwError "Factory predicate cannot instantiate its first nine original arguments"
    factoryType := body.instantiate1 arg
  let .forallE sName dataDomain afterData sKind := factoryType.consumeMData
    | throwError "Factory predicate source lost original data position nine"
  unless sName == `s && sKind == .default && resolveExisting dataDomain == dataOutput do
    throwError "Factory predicate source Data domain is not exactly the checked identity output"
  let .forallE hDName predicate _ hDKind := afterData.consumeMData
    | throwError "Factory predicate source lost original noncap position ten"
  -- The hD domain is independent of s, so no dummy term, substitution or new local is used.
  unless hDName == `hD && hDKind == .default && !predicate.hasLooseBVars do
    throwError "Factory predicate unexpectedly depends on the data argument or lost its literal hD binder"
  let predicate := resolveExisting predicate
  unless !predicate.hasMVar && !predicate.hasLevelMVar && !predicate.hasLooseBVars do
    throwError "Factory predicate has unresolved or escaping variables"
  let predicateNames : Array Lean.Name := #[`i, `j, `G, `z]
  let mut result := predicate
  for index in [:predicateNames.size] do
    let .forallE name _ body kind := result.consumeMData
      | throwError "Factory predicate lost one of its four original noncap foralls"
    let expectedKind := if index < 2 then Lean.BinderInfo.implicit else .default
    unless name == predicateNames[index]! && kind == expectedKind do
      throwError "Factory predicate original noncap names/order/kinds changed"
    result := body
  unless result.consumeMData.getAppFn.isConstOf ``Eq && result.consumeMData.getAppArgs.size == 3 do
    throwError "Factory predicate acquired an extra binder/let or lost its original equality"
  if recordType then
    pure ()
  return (predicate, familyArgs, coefficientArgs)

private def requireStoredTheoremLayout (name : Lean.Name) (names : Array Lean.Name)
    (implicitPositions : Array Nat) : Lean.CoreM Lean.ConstantInfo := do
  let info ← Lean.getConstInfo name
  let .thmInfo theoremInfo := info
    | throwError "Original generic noncap supplier is not its stored ordinary theorem"
  unless info.levelParams == [`u] && !info.type.hasFVar && !info.type.hasMVar &&
      !info.type.hasLevelMVar && !info.type.hasLooseBVars && !theoremInfo.value.hasFVar &&
      !theoremInfo.value.hasMVar && !theoremInfo.value.hasLevelMVar && !theoremInfo.value.hasLooseBVars do
    throwError "Original generic noncap supplier closed type/value or own universe changed"
  let mut rest := info.type
  for index in [:names.size] do
    let .forallE actualName _ body kind := rest.consumeMData
      | throwError "Original generic noncap supplier lost an argument"
    let expectedKind := if implicitPositions.contains index then Lean.BinderInfo.implicit else .default
    unless actualName == names[index]! && kind == expectedKind do
      throwError "Original generic noncap supplier changed its actual saved argument names/order/kinds"
    rest := body
  unless rest.consumeMData.getAppFn.isConstOf ``Eq && rest.consumeMData.getAppArgs.size == 3 do
    throwError "Original generic noncap supplier gained a binder/let or changed its result equality"
  return info

private def genericLayout (name : Lean.Name) : Lean.CoreM Lean.ConstantInfo :=
  requireStoredTheoremLayout name
    #[`x, `d, `n, `S, `hn, `β, `γ, `h, `D, `hD, `i, `j, `G, `z]
    #[0, 1, 2, 3, 4, 5, 6, 10, 11]

private def coefficientLayout (name : Lean.Name) : Lean.CoreM Lean.ConstantInfo :=
  requireStoredTheoremLayout name
    #[`x, `d, `n, `S, `hn, `anchor, `w, `hS, `hAb, `pos, `hR, `i, `j, `A, `z]
    #[11, 12]

private def applyStoredType (info : Lean.ConstantInfo) (args : Array Lean.Expr)
    : Lean.CoreM Lean.Expr := do
  let mut rest := info.type.instantiateLevelParams info.levelParams [.param `u]
  for arg in args do
    let .forallE _ _ body _ := rest.consumeMData
      | throwError "Original generic supplier application exceeded its authenticated forall telescope"
    rest := body.instantiate1 arg
  return rest

elab "p043_original_factory_noncap_predicate%" : term => do
  let (predicate, _, _) ← readBoundary
    ``P043RotationTensorInverseFactory.core ``p043OriginalFactoryDataIdentity
    ``P043RotationFullOrderedSection.Data ``P043RotationBetaTransport.family
    ``P037SameWitness.PairedShape.B ``originalCoefficientFamily true
  return predicate

elab "p043_original_factory_noncap_proof%" : term => do
  let (predicate, familyArgs, coefficientArgs) ← readBoundary
    ``P043RotationTensorInverseFactory.core ``p043OriginalFactoryDataIdentity
    ``P043RotationFullOrderedSection.Data ``P043RotationBetaTransport.family
    ``P037SameWitness.PairedShape.B ``originalCoefficientFamily false
  let genericInfo ← genericLayout ``P043RotationBetaTransport.noncap
  let coefficientInfo ← coefficientLayout ``P043RotationOriginalSource.coefficient_noncap
  let coefficientProof := Lean.mkAppN (Lean.mkConst coefficientInfo.name [.param `u]) coefficientArgs
  let coefficientType ← applyStoredType coefficientInfo coefficientArgs
  let afterFamily ← applyStoredType genericInfo familyArgs
  let .forallE hDName hDDomain _ hDKind := afterFamily.consumeMData
    | throwError "Original generic noncap supplier lost its hD argument after the exact nine family arguments"
  unless hDName == `hD && hDKind == .default do
    throwError "Original generic noncap supplier changed its hD argument"
  let proofArgs := familyArgs.push coefficientProof
  let proof := Lean.mkAppN (Lean.mkConst genericInfo.name [.param `u]) proofArgs
  let resultType ← applyStoredType genericInfo proofArgs
  let resultRawEqual := resultType == predicate
  let coefficientInputRawEqual := coefficientType == hDDomain
  pure ()
  unless resultRawEqual && !proof.hasMVar && !proof.hasLevelMVar && !proof.hasLooseBVars do
    throwError "Original generic supplier did not produce the exact resolved literal factory predicate"
  return proof

-- The private alias deliberately has eleven context lambdas followed by the
-- original generic supplier application, rather than the old unapplied public constant.
-- Its inferred application result is reclosed and compared with the full stored type.
def checkStoredGenericAlias (info : Lean.ConstantInfo) : Lean.CoreM Unit := do
  let .thmInfo theoremInfo := info
    | throwError "Factory noncap alias is not its ordinary theorem"
  unless info.levelParams == [`u] && !info.type.hasFVar && !info.type.hasMVar &&
      !info.type.hasLevelMVar && !info.type.hasLooseBVars && !theoremInfo.value.hasFVar &&
      !theoremInfo.value.hasMVar && !theoremInfo.value.hasLevelMVar && !theoremInfo.value.hasLooseBVars do
    throwError "Factory generic alias stored type/value or own universe is not closed"
  let contextNames : Array Lean.Name :=
    #[`x, `d, `n, `S, `hS, `hAb, `anchor, `hn, `w, `pos, `hR]
  let mut body := theoremInfo.value
  let mut binders : Array (Lean.Name × Lean.Expr × Lean.BinderInfo) := #[]
  for name in contextNames do
    let .lam actualName domain rest kind := body.consumeMData
      | throwError "Factory generic alias lost one of its eleven explicit context lambdas"
    unless actualName == name && kind == .default do
      throwError "Factory generic alias context lambda name/order/kind changed"
    binders := binders.push (name, domain, kind)
    body := rest
  let .const head levels := body.consumeMData.getAppFn
    | throwError "Factory generic alias has no literal original supplier head"
  let genericInfo ← genericLayout ``P043RotationBetaTransport.noncap
  let coefficientInfo ← coefficientLayout ``P043RotationOriginalSource.coefficient_noncap
  let args := body.consumeMData.getAppArgs
  unless head == genericInfo.name && levels == [.param `u] && args.size == 10 do
    throwError "Factory generic alias changed its exact original supplier, universe or ten applied arguments"
  let originalContext := (List.range 11).toArray.map (fun index => Lean.Expr.bvar (10 - index))
  let firstFive := #[originalContext[0]!, originalContext[1]!, originalContext[2]!,
    originalContext[3]!, originalContext[7]!]
  for index in [:firstFive.size] do
    unless args[index]! == firstFive[index]! do
      throwError "Factory generic alias changed x/d/n/S/hn"
  let coefficientArgs := #[originalContext[0]!, originalContext[1]!, originalContext[2]!,
    originalContext[3]!, originalContext[7]!, originalContext[6]!, originalContext[8]!,
    originalContext[4]!, originalContext[5]!, originalContext[9]!, originalContext[10]!]
  unless args[8]! == Lean.mkAppN (Lean.mkConst ``originalCoefficientFamily [.param `u]) coefficientArgs &&
      args[9]! == Lean.mkAppN (Lean.mkConst coefficientInfo.name [.param `u]) coefficientArgs do
    throwError "Factory generic alias changed the original coefficient family/proof or one of their eleven arguments"
  let mut reconstructedType ← applyStoredType genericInfo args
  for (name, domain, kind) in binders.reverse do
    reconstructedType := Lean.mkForall name kind domain reconstructedType
  unless reconstructedType == info.type do
    throwError "Factory generic alias full stored type is not the exact raw type of its original-supplier value"

end P043OriginalFactoryBoundaryType

p043_full_data_linearity_observe "original_column_026_noncap_literal_alias"
set_option profiler false in
set_option profiler.threshold 100 in
private theorem p043OriginalFactoryNoncapLiteralAlias :
    ∀ (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
      (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
      (hAb : EndpointIndexContracts.AbelianBoundary S) (anchor : Circle) (hn : 0<n)
      (w : Paired x d n S hn anchor) (pos : PositiveNormalConvention S)
      (hR : ReductionEndCondition S.bundle S.normalReduction),
      p043_original_factory_noncap_predicate% :=
  fun x d n S hS hAb anchor hn w pos hR =>
    @p043_original_factory_noncap_proof%

p043_full_data_linearity_observe "original_column_026_noncap_literal_alias_guard"
run_cmd do
  let info ← Lean.getConstInfo ``p043OriginalFactoryNoncapLiteralAlias
  let .thmInfo theoremInfo := info
    | throwError "Original noncap literal alias is not its ordinary theorem"
  unless info.levelParams == [`u] && !info.type.hasFVar && !info.type.hasMVar &&
      !info.type.hasLevelMVar && !info.type.hasLooseBVars &&
      !theoremInfo.value.hasMVar && !theoremInfo.value.hasLevelMVar do
    throwError "Original noncap literal alias type/value is not closed"
  Lean.Elab.Command.liftCoreM <|
    P043OriginalFactoryBoundaryType.checkStoredGenericAlias info
  let expected : Array Lean.Name :=
    #[`x, `d, `n, `S, `hS, `hAb, `anchor, `hn, `w, `pos, `hR, `i, `j, `G, `z]
  let mut rest := info.type
  for index in [:expected.size] do
    let .forallE name _ body bi := rest.consumeMData
      | throwError "Original noncap literal alias lost an original argument"
    let expectedKind := if index == 11 || index == 12 then Lean.BinderInfo.implicit else .default
    unless name == expected[index]! && bi == expectedKind do
      throwError "Original noncap literal alias full15 argument order/name/kind changed"
    rest := body
  unless rest.consumeMData.getAppFn.isConstOf ``Eq && rest.consumeMData.getAppArgs.size == 3 do
    throwError "Original noncap literal alias gained an argument/let or lost its equality result"

p043_full_data_linearity_observe "original_column_026_adapter_stored_identity_guard"
run_cmd do
  for declName in #[``p043OriginalFactoryDataIdentity] do
    let info ← Lean.getConstInfo declName
    let value ← match info with
      | .defnInfo definition => pure definition.value
      | _ => throwError "Original factory identity adapter has an unexpected declaration kind"
    unless info.levelParams == [`u] && !info.type.hasFVar && !info.type.hasMVar &&
        !info.type.hasLevelMVar && !info.type.hasLooseBVars &&
        !value.hasFVar && !value.hasMVar && !value.hasLevelMVar && !value.hasLooseBVars do
      throwError "Original factory adapter type/value/universe is not closed as expected"
    let lastName := `inputData
    let expected := #[`x, `d, `n, `S, `hS, `hAb, `anchor, `hn, `w, `pos, `hR, lastName]
    let mut rest := info.type
    let mut body := value
    let mut rows : Array Lean.Json := #[]
    for index in [:expected.size] do
      let .forallE name domain codomain bi := rest.consumeMData
        | throwError "Original identity adapter lost a context or input binder"
      let .lam bodyName _ bodyRest bodyKind := body.consumeMData
        | throwError "Original identity adapter body is not an ordinary lambda over its inputs"
      unless name == expected[index]! && bi == .default &&
          bodyName == name && bodyKind == .default do
        throwError "Original identity adapter binder order/kind changed"
      rows := rows.push (Lean.Json.mkObj [
        ("index", Lean.toJson index), ("name", Lean.toJson name.toString),
        ("binder_info", Lean.toJson (reprStr bi)),
        ("domain_hash_not_identity_proof", Lean.toJson (toString domain.hash))])
      rest := codomain
      body := bodyRest
    unless body.consumeMData == Lean.Expr.bvar 0 do
      throwError "Ordinary identity adapter body does not return precisely its supplied input"
    let mut predicateRows : Array Lean.Json := #[]
    unless rest.consumeMData.getAppFn.isConstOf ``P043RotationFullOrderedSection.Data &&
        rest.consumeMData.getAppArgs.size == 8 do
      throwError "Original Data identity adapter output is not its explicit eight-argument Data type"
    match rest.consumeMData with
    | .forallE .. => throwError "Unexpected extra identity-adapter output argument"
    | .letE .. => throwError "Unexpected trailing type let in identity adapter"
    | _ => pure ()
    pure ()

namespace P043OriginalFactoryKnownArguments

private def brief (e : Lean.Expr) : Lean.Json := Lean.Json.mkObj [
  ("head", Lean.toJson (e.consumeMData.getAppFn.constName?.map Lean.Name.toString)),
  ("app_arity", Lean.toJson e.consumeMData.getAppArgs.size),
  ("has_fvar", Lean.toJson e.hasFVar), ("has_mvar", Lean.toJson e.hasMVar),
  ("has_level_mvar", Lean.toJson e.hasLevelMVar),
  ("has_loose_bvar", Lean.toJson e.hasLooseBVars),
  ("cached_hash_not_identity_proof", Lean.toJson (toString e.hash))]

private def stage (label : String) : Lean.Elab.Tactic.TacticM Unit := do
  pure ()

def closeOriginalFactory (factoryName : Lean.Name) : Lean.Elab.Tactic.TacticM Unit :=
  Lean.Elab.Tactic.withMainContext do
    stage "RAW_KNOWN_ORIGINAL_ARGUMENTS_BEGIN"
    let factoryInfo ← Lean.getConstInfo factoryName
    let .defnInfo definition := factoryInfo
      | throwError "Original factory is no longer an ordinary definition"
    unless definition.levelParams == [`u] do
      throwError "Original factory own universe parameters changed"
    unless !definition.type.hasFVar && !definition.type.hasMVar &&
        !definition.type.hasLevelMVar && !definition.type.hasLooseBVars do
      throwError "Original factory stored type is not closed"
    unless !definition.value.hasFVar && !definition.value.hasMVar &&
        !definition.value.hasLevelMVar && !definition.value.hasLooseBVars do
      throwError "Original factory stored body is not closed"
    let expectedNames : Array Lean.Name :=
      #[`x, `d, `n, `S, `hn, `anchor, `B, `D, `r, `s, `hD, `R]
    let mut rest := definition.type
    let mut layout : Array Lean.Json := #[]
    for index in [:expectedNames.size] do
      let .forallE name _ body kind := rest.consumeMData
        | throwError "Original factory did not retain all twelve original foralls"
      let expectedKind := if index == 8 then Lean.BinderInfo.implicit else Lean.BinderInfo.default
      unless name == expectedNames[index]! && kind == expectedKind do
        throwError "Original factory binder name or kind changed at {index}: {name}"
      layout := layout.push (Lean.Json.mkObj [
        ("index", Lean.toJson index), ("name", Lean.toJson name.toString),
        ("implicit_rank_only", Lean.toJson (kind == Lean.BinderInfo.implicit))])
      rest := body
    match rest.consumeMData with
    | .forallE .. => throwError "Original factory acquired extra foralls"
    | .letE .. => throwError "Original factory acquired a trailing type-level let"
    | _ => pure ()
    let bDecl ← Lean.Meta.getLocalDeclFromUserName `originalB
    let familyDecl ← Lean.Meta.getLocalDeclFromUserName `originalFamily
    let dataDecl ← Lean.Meta.getLocalDeclFromUserName `originalData
    let noncapDecl ← Lean.Meta.getLocalDeclFromUserName `originalNoncap
    let rDecl ← Lean.Meta.getLocalDeclFromUserName `R
    let some originalBValue := bDecl.value? true
      | throwError "Original B is not the explicit unchanged original local let"
    let some originalFamilyValue := familyDecl.value? true
      | throwError "Original family is not the explicit unchanged original local let"
    let snapshot ← Lean.MonadMCtx.getMCtx
    let resolveExisting := fun (value : Lean.Expr) => (Lean.instantiateMVarsCore snapshot value).1
    let mut originalArgs : Array Lean.Expr := #[]
    for name in #[`x, `d, `n, `S, `hn, `anchor] do
      originalArgs := originalArgs.push (Lean.mkFVar (← Lean.Meta.getLocalDeclFromUserName name).fvarId)
    originalArgs := originalArgs ++ #[originalBValue, originalFamilyValue, Lean.mkNatLit 1,
      Lean.mkFVar dataDecl.fvarId, Lean.mkFVar noncapDecl.fvarId, Lean.mkFVar rDecl.fvarId]
    let args := originalArgs.map resolveExisting
    unless args.size == 12 do
      throwError "Original factory application is not the complete twelve-argument application"
    for argument in args do
      if argument.hasMVar || argument.hasLevelMVar || argument.hasLooseBVars then
        throwError "Original factory argument still has unresolved or loose variables"
    let factoryTerm := Lean.mkAppN (Lean.mkConst factoryName [.param `u]) args
    unless factoryTerm.getAppFn.isConstOf factoryName && factoryTerm.getAppArgs.size == 12 do
      throwError "Original factory term head or full application changed"
    if factoryTerm.hasMVar || factoryTerm.hasLevelMVar || factoryTerm.hasLooseBVars then
      throwError "Original factory term still has unresolved or loose variables"
    pure ()
    stage "RAW_ORIGINAL_FACTORY_TERM_READY_BEFORE_CHECKED_CLOSE"
    Lean.Elab.Tactic.closeMainGoal (Lean.Name.mkSimple "p043_original_factory_known_arguments") factoryTerm true
    stage "ORDINARY_CHECKED_FACTORY_CLOSE_RETURNED"

end P043OriginalFactoryKnownArguments

namespace P043OriginalFactoryIdentityAdapterClose

private def brief (e : Lean.Expr) : Lean.Json := Lean.Json.mkObj [
  ("head", Lean.toJson (e.consumeMData.getAppFn.constName?.map Lean.Name.toString)),
  ("app_arity", Lean.toJson e.consumeMData.getAppArgs.size),
  ("has_fvar", Lean.toJson e.hasFVar), ("has_mvar", Lean.toJson e.hasMVar),
  ("has_level_mvar", Lean.toJson e.hasLevelMVar),
  ("has_loose_bvar", Lean.toJson e.hasLooseBVars),
  ("cached_hash_not_identity_proof", Lean.toJson (toString e.hash))]

private def applicationType (value : Lean.Expr) : Lean.CoreM Lean.Expr := do
  let .const name levels := value.consumeMData.getAppFn
    | throwError "Identity-adapter readback requires its literal supplier constant head"
  let info ← Lean.getConstInfo name
  unless info.levelParams.length == levels.length do
    throwError "Identity-adapter readback supplier universe arity changed"
  let mut rest := info.type.instantiateLevelParams info.levelParams levels
  for arg in value.consumeMData.getAppArgs do
    let .forallE _ _ body _ := rest.consumeMData
      | throwError "Identity-adapter readback requires an unexpected non-forall reduction"
    rest := body.instantiate1 arg
  return rest

private def adapterInputOutput (name : Lean.Name) (contextArgs : Array Lean.Expr)
    (input : Lean.Expr) : Lean.CoreM (Lean.Expr × Lean.Expr) := do
  let info ← Lean.getConstInfo name
  unless info.levelParams == [`u] do
    throwError "Ordinary identity adapter own universe changed"
  let mut rest := info.type.instantiateLevelParams info.levelParams [.param `u]
  for arg in contextArgs do
    let .forallE _ _ body _ := rest.consumeMData
      | throwError "Identity adapter lost an original context argument"
    rest := body.instantiate1 arg
  let .forallE _ inputType outputType kind := rest.consumeMData
    | throwError "Identity adapter lost its explicit original input"
  unless kind == .default do
    throwError "Identity adapter input is no longer explicit"
  return (inputType, outputType.instantiate1 input)

private def stage (label : String) : Lean.Elab.Tactic.TacticM Unit := do
  pure ()

def closeWithIdentities (factoryName transportedName noncapName dataIdentityName noncapAliasName noncapPrivateName : Lean.Name)
    : Lean.Elab.Tactic.TacticM Unit := Lean.Elab.Tactic.withMainContext do
  stage "IDENTITY_ADAPTER_RAW_ARGUMENTS_BEGIN"
  let factoryInfo ← Lean.getConstInfo factoryName
  let .defnInfo definition := factoryInfo
    | throwError "Original factory is no longer an ordinary definition"
  unless definition.levelParams == [`u] &&
      !definition.type.hasFVar && !definition.type.hasMVar && !definition.type.hasLevelMVar &&
      !definition.type.hasLooseBVars && !definition.value.hasFVar && !definition.value.hasMVar &&
      !definition.value.hasLevelMVar && !definition.value.hasLooseBVars do
    throwError "Original factory closed stored type/body or own universe changed"
  let expectedNames : Array Lean.Name := #[`x, `d, `n, `S, `hn, `anchor, `B, `D, `r, `s, `hD, `R]
  let mut layoutRest := definition.type
  let mut layout : Array Lean.Json := #[]
  for index in [:expectedNames.size] do
    let .forallE name _ body kind := layoutRest.consumeMData
      | throwError "Original factory lost one of its twelve foralls"
    let expectedKind := if index == 8 then Lean.BinderInfo.implicit else Lean.BinderInfo.default
    unless name == expectedNames[index]! && kind == expectedKind do
      throwError "Original factory name/order/kind changed before identity adaptation"
    layout := layout.push (Lean.Json.mkObj [
      ("index", Lean.toJson index), ("name", Lean.toJson name.toString),
      ("binder_info", Lean.toJson (reprStr kind))])
    layoutRest := body
  match layoutRest.consumeMData with
  | .forallE .. => throwError "Original factory acquired an extra argument"
  | .letE .. => throwError "Original factory acquired a trailing type let"
  | _ => pure ()
  let bDecl ← Lean.Meta.getLocalDeclFromUserName `originalB
  let familyDecl ← Lean.Meta.getLocalDeclFromUserName `originalFamily
  let dataDecl ← Lean.Meta.getLocalDeclFromUserName `originalData
  let noncapDecl ← Lean.Meta.getLocalDeclFromUserName `originalNoncap
  let factoryDataDecl ← Lean.Meta.getLocalDeclFromUserName `factoryData
  let factoryNoncapDecl ← Lean.Meta.getLocalDeclFromUserName `factoryNoncap
  let rDecl ← Lean.Meta.getLocalDeclFromUserName `R
  let some originalBValue := bDecl.value? true
    | throwError "Original B let was replaced"
  let some originalFamilyValue := familyDecl.value? true
    | throwError "Original family let was replaced"
  let some originalDataValue := dataDecl.value? true
    | throwError "Original transportedData let was replaced"
  unless originalDataValue.consumeMData.getAppFn.isConstOf transportedName do
    throwError "Original Data producer head changed before identity adaptation"
  let some dataIdentityValue := factoryDataDecl.value? true
    | throwError "Factory Data identity application is not its separate local let"
  let some literalNoncapValue := factoryNoncapDecl.value? true
    | throwError "Factory original noncap literal alias application is not its separate local let"
  let snapshot ← Lean.MonadMCtx.getMCtx
  let resolveExisting := fun (value : Lean.Expr) => (Lean.instantiateMVarsCore snapshot value).1
  let mut contextArgs : Array Lean.Expr := #[]
  for name in #[`x, `d, `n, `S, `hS, `hAb, `anchor, `hn, `w, `pos, `hR] do
    contextArgs := contextArgs.push (Lean.mkFVar (← Lean.Meta.getLocalDeclFromUserName name).fvarId)
  contextArgs := contextArgs.map resolveExisting
  let originalData := Lean.mkFVar dataDecl.fvarId
  let originalNoncap := Lean.mkFVar noncapDecl.fvarId
  let expectedDataValue := Lean.mkAppN (Lean.mkConst dataIdentityName [.param `u])
    (contextArgs.push originalData)
  let expectedNoncapValue := Lean.mkAppN (Lean.mkConst noncapAliasName [.param `u]) contextArgs
  unless resolveExisting dataIdentityValue == expectedDataValue do
    throwError "Factory Data adapter changed its ordinary identity head, original context, or exact original input fvar"
  unless resolveExisting literalNoncapValue == expectedNoncapValue do
    throwError "Factory noncap changed the exact literal alias head or original context arguments"
  let aliasNoncapInfo ← Lean.getConstInfo noncapAliasName
  let .thmInfo aliasNoncapTheorem := aliasNoncapInfo
    | throwError "Factory noncap literal alias is no longer its ordinary theorem"
  unless aliasNoncapInfo.levelParams == [`u] && !aliasNoncapInfo.type.hasFVar &&
      !aliasNoncapInfo.type.hasMVar && !aliasNoncapInfo.type.hasLevelMVar &&
      !aliasNoncapInfo.type.hasLooseBVars &&
      !aliasNoncapTheorem.value.hasMVar && !aliasNoncapTheorem.value.hasLevelMVar do
    throwError "Factory noncap literal alias is not its closed ordinary theorem"
  P043OriginalFactoryBoundaryType.checkStoredGenericAlias aliasNoncapInfo
  let publicNoncapInfo ← Lean.getConstInfo noncapName
  let privateNoncapInfo ← Lean.getConstInfo noncapPrivateName
  let .thmInfo publicNoncapTheorem := publicNoncapInfo
    | throwError "Original public noncap supplier is no longer its theorem"
  let .defnInfo privateNoncapDefinition := privateNoncapInfo
    | throwError "Existing original noncap whole proof is no longer its private definition"
  unless publicNoncapInfo.levelParams == [`u] && privateNoncapInfo.levelParams == [`u] &&
      !publicNoncapInfo.type.hasFVar && !publicNoncapInfo.type.hasMVar &&
      !publicNoncapInfo.type.hasLevelMVar && !publicNoncapInfo.type.hasLooseBVars &&
      !privateNoncapInfo.type.hasFVar && !privateNoncapInfo.type.hasMVar &&
      !privateNoncapInfo.type.hasLevelMVar && !privateNoncapInfo.type.hasLooseBVars &&
      !privateNoncapDefinition.value.hasFVar && !privateNoncapDefinition.value.hasMVar &&
      !privateNoncapDefinition.value.hasLevelMVar && !privateNoncapDefinition.value.hasLooseBVars &&
      publicNoncapTheorem.value.consumeMData == Lean.mkConst privateNoncapInfo.name [.param `u] do
    throwError "Original public noncap is not the exact closed unapplied existing private proof"
  let (dataInputType, dataOutputType) ← adapterInputOutput dataIdentityName contextArgs originalData
  let producerDataType ← applicationType (resolveExisting originalDataValue)
  let producerNoncapType ← applicationType (Lean.mkAppN (Lean.mkConst noncapName [.param `u]) contextArgs)
  let literalNoncapType ← applicationType expectedNoncapValue
  let mut originalArgs : Array Lean.Expr := #[]
  for name in #[`x, `d, `n, `S, `hn, `anchor] do
    originalArgs := originalArgs.push (Lean.mkFVar (← Lean.Meta.getLocalDeclFromUserName name).fvarId)
  originalArgs := originalArgs ++ #[originalBValue, originalFamilyValue, Lean.mkNatLit 1,
    originalData, originalNoncap, Lean.mkFVar rDecl.fvarId]
  originalArgs := originalArgs.map resolveExisting
  let args := originalArgs.set! 9 (Lean.mkFVar factoryDataDecl.fvarId)
    |>.set! 10 (Lean.mkFVar factoryNoncapDecl.fvarId)
  unless args.size == 12 do
    throwError "Adapted factory application no longer has all twelve original argument positions"
  for index in [:args.size] do
    if index != 9 && index != 10 then
      unless args[index]! == originalArgs[index]! do
        throwError "Identity adaptation changed an original argument outside positions9/10"
    if args[index]!.hasMVar || args[index]!.hasLevelMVar || args[index]!.hasLooseBVars then
      throwError "An adapted factory argument remains unresolved or loose"
  let mut rest := definition.type.instantiateLevelParams definition.levelParams [.param `u]
  let mut dataDomain : Lean.Expr := Lean.mkSort .zero
  let mut noncapDomain : Lean.Expr := Lean.mkSort .zero
  for index in [:args.size] do
    let .forallE _ domain body _ := rest.consumeMData
      | throwError "Original factory domain readback lost the fixed twelve-forall telescope"
    if index == 9 then dataDomain := domain
    if index == 10 then noncapDomain := domain
    rest := body.instantiate1 args[index]!
  let comparisons : Array (String × Lean.Expr × Lean.Expr) := #[
    ("data_input_vs_original_producer_declared_result", dataInputType, producerDataType),
    ("original_public_noncap_vs_original_observed_local_type", producerNoncapType, noncapDecl.type),
    ("data_input_vs_original_observed_local_type", dataInputType, dataDecl.type),
    ("data_output_vs_exact_instantiated_factory_domain9", dataOutputType, dataDomain),
    ("literal_noncap_result_vs_exact_instantiated_factory_domain10", literalNoncapType, noncapDomain),
    ("data_output_vs_new_factoryData_local_type", dataOutputType, factoryDataDecl.type),
    ("literal_noncap_result_vs_new_factoryNoncap_local_type", literalNoncapType, factoryNoncapDecl.type)]
  let mut typeRows : Array Lean.Json := #[]
  let mut allRawEqual := true
  for (label, lhs, rhs) in comparisons do
    let left := resolveExisting lhs
    let right := resolveExisting rhs
    let equal := left == right
    allRawEqual := allRawEqual && equal
    typeRows := typeRows.push (Lean.Json.mkObj [
      ("label", Lean.toJson label), ("full_Expr_raw_equal_after_existing_assignment_resolution", Lean.toJson equal),
      ("left", brief left), ("right", brief right)])
  let factoryTerm := Lean.mkAppN (Lean.mkConst factoryName [.param `u]) args
  unless factoryTerm.getAppFn.isConstOf factoryName && factoryTerm.getAppArgs.size == 12 do
    throwError "Adapted factory application changed its original head or argument count"
  pure ()
  -- CP504: inspect only actual failed raw comparisons, before the unchanged guard.
  -- This never normalizes, changes the context, proves convertibility, or closes a goal.
  unless allRawEqual do
    let node := fun (e : Lean.Expr) =>
      match e.consumeMData with
      | .fvar id => Lean.Json.mkObj [("kind", Lean.toJson "fvar"),
          ("fvar_id", Lean.toJson id.name.toString)]
      | .mvar id => Lean.Json.mkObj [("kind", Lean.toJson "mvar"),
          ("mvar_id", Lean.toJson id.name.toString)]
      | .bvar index => Lean.Json.mkObj [("kind", Lean.toJson "bvar"),
          ("index", Lean.toJson index)]
      | .const name levels => Lean.Json.mkObj [("kind", Lean.toJson "const"),
          ("name", Lean.toJson name.toString), ("levels", Lean.toJson (levels.map reprStr))]
      | .lam name _ _ kind => Lean.Json.mkObj [("kind", Lean.toJson "lam"),
          ("name", Lean.toJson name.toString), ("binder_info", Lean.toJson (reprStr kind))]
      | .forallE name _ _ kind => Lean.Json.mkObj [("kind", Lean.toJson "forall"),
          ("name", Lean.toJson name.toString), ("binder_info", Lean.toJson (reprStr kind))]
      | .letE name _ _ _ nondep => Lean.Json.mkObj [("kind", Lean.toJson "let"),
          ("name", Lean.toJson name.toString), ("nondependent", Lean.toJson nondep)]
      | .sort level => Lean.Json.mkObj [("kind", Lean.toJson "sort"),
          ("level", Lean.toJson (reprStr level))]
      | .lit value => Lean.Json.mkObj [("kind", Lean.toJson "literal"),
          ("value", Lean.toJson (reprStr value))]
      | .proj name index _ => Lean.Json.mkObj [("kind", Lean.toJson "projection"),
          ("name", Lean.toJson name.toString), ("index", Lean.toJson index)]
      | .app .. => Lean.Json.mkObj [("kind", Lean.toJson "app")]
      | .mdata .. => Lean.Json.mkObj [("kind", Lean.toJson "metadata")]
    let spine := fun (e : Lean.Expr) => Lean.Json.mkObj [
      ("root", node e), ("brief", brief e), ("head", node e.consumeMData.getAppFn),
      ("argument_roots", Lean.Json.arr (e.consumeMData.getAppArgs.map node))]
    let slots := fun (lhs rhs : Lean.Expr) => Id.run do
      let leftArgs := lhs.consumeMData.getAppArgs
      let rightArgs := rhs.consumeMData.getAppArgs
      let mut rows : Array Lean.Json := #[]
      for index in [:min (min leftArgs.size rightArgs.size) 32] do
        let left := leftArgs[index]!
        let right := rightArgs[index]!
        let equal := left == right
        rows := rows.push (Lean.Json.mkObj [
          ("index", Lean.toJson index), ("full_raw_equal", Lean.toJson equal),
          ("left", spine left), ("right", spine right),
          ("bounded_difference_if_unequal", if equal then Lean.Json.null
            else P043OriginalNoncapRawDiagnostic.compareRaw left right)])
      return Lean.Json.mkObj [("left_arity", Lean.toJson leftArgs.size),
        ("right_arity", Lean.toJson rightArgs.size), ("rows", Lean.Json.arr rows),
        ("all_common_slots_covered", Lean.toJson (decide (min leftArgs.size rightArgs.size <= 32)))]
    let mut failedRows : Array Lean.Json := #[]
    for (label, lhs, rhs) in comparisons do
      let left := resolveExisting lhs
      let right := resolveExisting rhs
      unless left == right do
        failedRows := failedRows.push (Lean.Json.mkObj [
          ("label", Lean.toJson label), ("left", spine left), ("right", spine right),
          ("bounded_full_comparison", P043OriginalNoncapRawDiagnostic.compareRaw left right),
          ("top_application_slots", slots left right)])
    let mut localRows : Array Lean.Json := #[]
    let mut localCount := 0
    for decl in (← Lean.getLCtx) do
      localCount := localCount + 1
      if localRows.size < 256 then
        localRows := localRows.push (Lean.Json.mkObj [
          ("fvar_id", Lean.toJson decl.fvarId.name.toString),
          ("user_name", Lean.toJson decl.userName.toString),
          ("binder_info", Lean.toJson (reprStr decl.binderInfo)),
          ("type", spine (resolveExisting decl.type)),
          ("let_value_if_any", ((decl.value? true).map (fun value =>
            spine (resolveExisting value))).getD Lean.Json.null)])
    let leftDataArgs := (resolveExisting dataOutputType).consumeMData.getAppArgs
    let rightDataArgs := (resolveExisting dataDomain).consumeMData.getAppArgs
    let familySlotComparison :=
      if leftDataArgs.size == 8 && rightDataArgs.size == 8 then
        slots leftDataArgs[6]! rightDataArgs[6]!
      else Lean.Json.null
    pure ()
  unless allRawEqual do
    throwError "Original supplier or exact factory boundary raw type comparison failed; preserve this actual negative and do not claim the representation matched"
  stage "IDENTITY_ADAPTER_EXACT_POSITIONS9_10_GUARDS_RETURNED"
  Lean.Elab.Tactic.closeMainGoal (Lean.Name.mkSimple "p043_original_factory_identity_adapted_arguments") factoryTerm true
  stage "IDENTITY_ADAPTED_ORDINARY_CHECKED_CLOSE_RETURNED"

end P043OriginalFactoryIdentityAdapterClose

p043_full_data_linearity_observe "original_column_026"
def core (s : P043RotationSelectedCore.Core x d n S hS hAb anchor hn w.Q.D7
    (P026Original.ofOriginal x d n S hS hAb pos anchor hn w.Q hR).D28
    (P026Original.ofOriginal x d n S hS hAb pos anchor hn w.Q hR).D29)
    (R : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S)
    (originalNativeAdjoint S) 1) : OriginalCore S 1 R := by
  exact @P043RotationTensorInverseFactory.core.{u}
    x d n S hn anchor w.B FB 1
    (@p043OriginalFactoryDataIdentity.{u} x d n S hS hAb anchor hn w pos hR
      (@transportedData.{u} x d n S hS hAb anchor hn w pos hR s))
    (@p043OriginalFactoryNoncapLiteralAlias.{u} x d n S hS hAb anchor hn w pos hR) R

variable (s : P043RotationSelectedCore.Core x d n S hS hAb anchor hn w.Q.D7
    (P026Original.ofOriginal x d n S hS hAb pos anchor hn w.Q hR).D28
    (P026Original.ofOriginal x d n S hS hAb pos anchor hn w.Q hR).D29)

-- Store only the two concrete endpoints already used by original 027.
-- These declarations introduce no arbitrary Factory inputData argument.
private theorem p043OriginalConcreteCoreFactoryEq
    (R : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S)
      (originalNativeAdjoint S) 1) :
    (core x d n S hS hAb anchor hn w pos hR s R) =
      (@P043RotationTensorInverseFactory.core.{u}
        x d n S hn anchor w.B FB 1
        (@p043OriginalFactoryDataIdentity.{u} x d n S hS hAb anchor hn w pos hR
          (@transportedData.{u} x d n S hS hAb anchor hn w pos hR s))
        (@p043OriginalFactoryNoncapLiteralAlias.{u} x d n S hS hAb anchor hn w pos hR) R) := rfl

private theorem p043OriginalConcreteTransportedDataIdentityEq :
    (@p043OriginalFactoryDataIdentity.{u} x d n S hS hAb anchor hn w pos hR
      (@transportedData.{u} x d n S hS hAb anchor hn w pos hR s)) =
      (@transportedData.{u} x d n S hS hAb anchor hn w pos hR s) := rfl

p043_full_data_linearity_observe "original_column_027"
theorem core_physical (R : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S)
    (originalNativeAdjoint S) 1) :
    physicalTensor S R (core x d n S hS hAb anchor hn w pos hR s R)=
      P043RotationTensorWeighted.tensor x d n S hn w.B.D.charts FB
        (transportedData x d n S hS hAb anchor hn w pos hR s)
        (P043RotationPhysicalCutoff.fA x d n S hn anchor w.B) :=
  by
    exact Eq.trans
      (congrArg
        (fun originalCore => physicalTensor S R originalCore)
        (p043OriginalConcreteCoreFactoryEq.{u}
          (x := x) (d := d) (n := n) (S := S) (hS := hS) (hAb := hAb)
          (anchor := anchor) (hn := hn) (w := w) (pos := pos) (hR := hR)
          (s := s) (R := R)))
      (Eq.trans
        (@P043RotationTensorInverseFactory.core_physical.{u}
          x d n S hn anchor w.B FB 1
          (@p043OriginalFactoryDataIdentity.{u} x d n S hS hAb anchor hn w pos hR
            (@transportedData.{u} x d n S hS hAb anchor hn w pos hR s))
          (@p043OriginalFactoryNoncapLiteralAlias.{u} x d n S hS hAb anchor hn w pos hR) R)
        (congrArg
          (fun data => P043RotationTensorWeighted.tensor x d n S hn w.B.D.charts FB
            data (P043RotationPhysicalCutoff.fA x d n S hn anchor w.B))
          (p043OriginalConcreteTransportedDataIdentityEq.{u}
            (x := x) (d := d) (n := n) (S := S) (hS := hS) (hAb := hAb)
            (anchor := anchor) (hn := hn) (w := w) (pos := pos) (hR := hR)
            (s := s))))

#print axioms core
#print axioms core_physical
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationCompactToOriginal

end
end SourceAssemblyPart12

end P043SourceLocalInverseAssemblyPart3

