import K036TargetTwoSyntax
import K036WholeScalarAddition
import K036WholeScalarAction
namespace P043WholeTwoSupplierInput
open Lean Meta Elab Term

/- Select the unchanged original source-section terms from the accepted scalar
law's complete original type. This only supplies an elaboration expression;
ordinary term checking, declaration elaboration and kernel checking remain. -/
p043_target_literal_observe "whole_original_source_term_001_syntax"
syntax (name := p043WholeOriginalSourceTerm)
  "p043_whole_original_source_term% " str : term

p043_target_literal_observe "whole_original_source_term_002_handler"
@[term_elab p043WholeOriginalSourceTerm]
def elabOriginalSourceTerm : TermElab := fun stx expectedType? => do
  let label := stx[1].isStrLit?.getD "invalid"
  unless label == "smul_cs" || label == "smul_s" || label == "smul_operand" do
    throwError "Unexpected original Whole source-section term mode"
  record ("source_" ++ label) "ENTRY"
  let scalarName :=
    ``KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationCapTargetLinearity.outgoing_scalar_smul
  let info ← getConstInfo scalarName
  let .thmInfo scalarInfo := info
    | throwError "Original scalar supplier is not its accepted ordinary theorem"
  unless info.levelParams == [`u] && !info.type.hasFVar &&
      !info.type.hasMVar && !info.type.hasLevelMVar && !info.type.hasLooseBVars &&
      !scalarInfo.value.hasFVar && !scalarInfo.value.hasMVar &&
      !scalarInfo.value.hasLevelMVar && !scalarInfo.value.hasLooseBVars &&
      !scalarInfo.value.getUsedConstants.contains ``sorryAx do
    throwError "Original scalar supplier lost its closed full type/value"
  let names : Array Name :=
    #[`x, `d, `n, Name.anonymous, `S, `hS, `hAb, `anchor, `hn, `w,
      `D26, `delta, `mu, `pos, `hR, `c, `s, `q, `z]
  let lctx ← getLCtx
  let mut args : Array Expr := #[]
  for index in [:19] do
    if index == 3 then
      let mut instances : Array Expr := #[]
      for decl in lctx do
        let type := decl.type.consumeMData
        if decl.binderInfo == .instImplicit && type.isAppOfArity ``NeZero 3 &&
            type.getAppArgs[2]!.consumeMData == args[2]! then
          instances := instances.push decl.toExpr
      unless instances.size == 1 do
        throwError "Original Whole source term lost its unique actual NeZero n"
      args := args.push instances[0]!
    else
      args := args.push (← originalLocal lctx names[index]!)
  let rawSType ← inferType args[4]!
  let .const setupName levels := rawSType.consumeMData.getAppFn
    | throwError "Original Whole source term changed the original S type head"
  unless setupName == ``KnotHolonomy.FullContracts20261013.ASDSetup.Raw &&
      levels == [.param `u] do
    throwError "Original Whole source term changed the original S universe"
  let rawLocalSType ← inferType args[16]!
  let localTypeSnapshot ← Lean.MonadMCtx.getMCtx
  let localSType := (Lean.instantiateMVarsCore localTypeSnapshot rawLocalSType).1
  let mut result := info.type.instantiateLevelParams info.levelParams levels
  for index in [:19] do
    let .forallE name domain body kind := result.consumeMData
      | throwError "Original scalar supplier lost a full19 binder"
    unless kind == (if index == 3 then .instImplicit else .default) &&
        (index == 3 || name == names[index]!) do
      throwError "Original scalar supplier changed its full19 binder order/kinds"
    if index == 3 then
      unless domain.consumeMData.isAppOfArity ``NeZero 3 &&
          domain.consumeMData.getAppArgs[2]!.consumeMData == args[2]! do
        throwError "Original scalar supplier changed its actual NeZero n"
    if index == 16 then
      unless domain.consumeMData == localSType.consumeMData do
        -- Observe only this actual rejected pair. The original guard/throw
        -- remains below, and no updated metavariable snapshot is committed.
        try
          let snapshot ← Lean.MonadMCtx.getMCtx
          let resolveExisting := fun (value : Expr) =>
            (Lean.instantiateMVarsCore snapshot value).1
          let normalizeLevels : Expr → Expr :=
            Expr.replace fun expression => match expression with
              | .sort level =>
                let normalized := level.normalize
                if normalized == level then none else some (.sort normalized)
              | .const name levels =>
                let normalized := levels.map Level.normalize
                if normalized == levels then none else some (.const name normalized)
              | _ => none
          let brief := fun (e : Expr) => Json.mkObj [
            ("head", toJson (e.consumeMData.getAppFn.constName?.map Name.toString)),
            ("app_arity", toJson e.consumeMData.getAppArgs.size),
            ("has_fvar", toJson e.hasFVar), ("has_mvar", toJson e.hasMVar),
            ("has_level_mvar", toJson e.hasLevelMVar),
            ("has_loose_bvar", toJson e.hasLooseBVars),
            ("cached_hash_not_identity_proof", toJson (toString e.hash))]
          let node := fun (e : Expr) => match e.consumeMData with
            | .fvar id => Json.mkObj [("kind", toJson "fvar"),
                ("name", toJson id.name.toString)]
            | .mvar id => Json.mkObj [("kind", toJson "mvar"),
                ("name", toJson id.name.toString),
                ("direct_assignment_present", toJson (snapshot.getExprAssignmentCore? id).isSome),
                ("delayed_assignment_present", toJson (snapshot.getDelayedMVarAssignmentCore? id).isSome)]
            | .bvar index => Json.mkObj [("kind", toJson "bvar"), ("index", toJson index)]
            | .const name levels => Json.mkObj [("kind", toJson "const"),
                ("name", toJson name.toString), ("levels", toJson (levels.map reprStr))]
            | .sort level => Json.mkObj [("kind", toJson "sort"), ("level", toJson (reprStr level))]
            | .app .. => Json.mkObj [("kind", toJson "app")]
            | .lam name _ _ kind => Json.mkObj [("kind", toJson "lam"),
                ("name", toJson name.toString), ("binder_info", toJson (reprStr kind))]
            | .forallE name _ _ kind => Json.mkObj [("kind", toJson "forall"),
                ("name", toJson name.toString), ("binder_info", toJson (reprStr kind))]
            | .letE name _ _ _ nondep => Json.mkObj [("kind", toJson "let"),
                ("name", toJson name.toString), ("nondependent", toJson nondep)]
            | .lit value => Json.mkObj [("kind", toJson "literal"),
                ("value", toJson (reprStr value))]
            | .proj name index _ => Json.mkObj [("kind", toJson "projection"),
                ("name", toJson name.toString), ("index", toJson index)]
            | .mdata .. => Json.mkObj [("kind", toJson "metadata")]
          let spine := fun (e : Expr) => Json.mkObj [
            ("root", node e), ("brief", brief e), ("head", node e.consumeMData.getAppFn),
            ("argument_roots", Json.arr (e.consumeMData.getAppArgs.map node))]
          let outline := fun (e : Expr) => Json.mkObj [
            ("spine", spine e),
            ("argument_spines", Json.arr (e.consumeMData.getAppArgs.map spine))]
          let rawLeft := domain.consumeMData
          let rawRight := localSType.consumeMData
          let resolvedLeft := (resolveExisting domain).consumeMData
          let resolvedRight := (resolveExisting localSType).consumeMData
          let levelLeft := normalizeLevels rawLeft
          let levelRight := normalizeLevels rawRight
          let resolvedLevelLeft := normalizeLevels resolvedLeft
          let resolvedLevelRight := normalizeLevels resolvedRight
          let mut pending := #[domain, localSType]
          let mut next := 0
          let mut seen : Lean.ExprStructMap Bool := {}
          let mut assignmentRows : Array Json := #[]
          let mut termNames : Array Name := #[]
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
                assignmentRows := assignmentRows.push (Json.mkObj [
                  ("id", toJson id.name.toString),
                  ("direct_assignment_present", toJson assigned.isSome),
                  ("delayed_assignment_present", toJson (snapshot.getDelayedMVarAssignmentCore? id).isSome),
                  ("assigned_raw_root", (assigned.map outline).getD Json.null),
                  ("assigned_snapshot_resolved_root", (assigned.map (fun value =>
                    outline (resolveExisting value))).getD Json.null)])
            | .app fn arg => pending := pending.push fn |>.push arg
            | .lam _ type body _ | .forallE _ type body _ => pending := pending.push type |>.push body
            | .letE _ type value body _ => pending := pending.push type |>.push value |>.push body
            | .mdata _ body | .proj _ _ body => pending := pending.push body
            | _ => pure ()
          record ("source_" ++ label) "ACTUAL_REJECTED_LOCAL_CARRIER_BEFORE_UNCHANGED_THROW" [
            ("original_raw_carriers_equal", toJson (rawLeft == rawRight)),
            ("raw_left", outline rawLeft), ("raw_right", outline rawRight),
            ("existing_assignment_resolved_carriers_equal", toJson (resolvedLeft == resolvedRight)),
            ("resolved_left", outline resolvedLeft), ("resolved_right", outline resolvedRight),
            ("only_level_normalized_carriers_equal", toJson (levelLeft == levelRight)),
            ("level_normalized_left", outline levelLeft), ("level_normalized_right", outline levelRight),
            ("existing_assignment_then_level_normalized_carriers_equal", toJson (resolvedLevelLeft == resolvedLevelRight)),
            ("resolved_level_normalized_left", outline resolvedLevelLeft),
            ("resolved_level_normalized_right", outline resolvedLevelRight),
            ("assignment_rows", Json.arr assignmentRows),
            ("assignment_walk_visited", toJson next),
            ("assignment_walk_complete", toJson (decide (next >= pending.size))),
            ("actual_original_s", node args[16]!),
            ("snapshot_read_only_never_committed", toJson true),
            ("whnf_isDefEq_unfolding_assignment_or_proof_close_performed", toJson false),
            ("original_carrier_guard_and_throw_unchanged", toJson true)]
        catch _ =>
          pure () -- A diagnostic failure must not replace the original guard.
        throwError "Original scalar source term changed the exact local s carrier"
    result := body.instantiate1 args[index]!
  let equation := result.consumeMData.headBeta.consumeMData
  unless equation.isAppOfArity ``Eq 3 do
    throwError "Original scalar supplier lost its complete equality"
  let eqArgs := equation.getAppArgs
  let scalarSource : Expr → TermElabM Expr := fun expression => do
    let field := expression.consumeMData.headBeta.consumeMData
    unless field.isAppOfArity
        ``KnotHolonomy.ContractRevision20261117.SourceForward0306.P037OriginalSourceSections.SourceSectionShape.scalar 9 do
      throwError "Original scalar supplier changed its literal scalar field"
    let fieldArgs := field.getAppArgs
    unless fieldArgs[7]!.consumeMData == args[17]! &&
        fieldArgs[8]!.consumeMData == args[18]! do
      throwError "Original scalar supplier changed the actual q/z endpoints"
    let source := fieldArgs[6]!.consumeMData.headBeta.consumeMData
    unless source.isAppOfArity
        ``KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationOutgoingPhysicalTargetSource.sourceSection 16 do
      throwError "Original scalar supplier changed its full16 source-section producer"
    let sourceArgs := source.getAppArgs
    for index in [:15] do
      unless sourceArgs[index]!.consumeMData == args[index]! do
        throwError "Original scalar supplier changed an actual geometry/weight/source argument"
    return source
  let scaledSource ← scalarSource eqArgs[1]!
  let output := eqArgs[2]!.consumeMData.headBeta.consumeMData
  unless output.isAppOfArity ``HSMul.hSMul 6 &&
      output.getAppArgs[4]!.consumeMData == args[15]! do
    throwError "Original scalar supplier changed its scalar action output"
  let unscaledSource ← scalarSource output.getAppArgs[5]!
  unless unscaledSource.getAppArgs[15]!.consumeMData == args[16]! do
    throwError "Original scalar supplier changed the exact original s input"
  let scaled := scaledSource.getAppArgs[15]!.consumeMData.headBeta.consumeMData
  unless scaled.isAppOfArity ``HSMul.hSMul 6 do
    throwError "Original scalar supplier lost its actual input scalar action"
  let scaledArgs := scaled.getAppArgs
  unless scaledArgs[0]!.consumeMData.isConstOf ``Real &&
      scaledArgs[1]!.consumeMData == localSType.consumeMData &&
      scaledArgs[2]!.consumeMData == localSType.consumeMData &&
      scaledArgs[4]!.consumeMData == args[15]! &&
      scaledArgs[5]!.consumeMData == args[16]! do
    throwError "Original scalar supplier changed its c/s action or original carrier"
  let selected := if label == "smul_cs" then scaledSource
    else if label == "smul_s" then unscaledSource else scaled
  if selected.hasMVar || selected.hasLevelMVar || selected.hasLooseBVars then
    throwError "Original Whole source term has unresolved or loose expressions"
  record ("source_" ++ label) "EXACT_STORED_SOURCE_TERM_SELECTED" [
    ("accepted_original_supplier", toJson info.name.toString),
    ("original_full19_context_instantiated", toJson true),
    ("original_full16_source_term_preserved", toJson true),
    ("input_dictionary_from_accepted_type", toJson true),
    ("dictionary_rebuilt_or_typeclass_synthesized", toJson false),
    ("selected_expression_hash", toJson (toString selected.hash))]
  let checked ← ensureHasType expectedType? selected
  record ("source_" ++ label) "ORDINARY_TERM_RETURNED"
  return checked

p043_target_literal_observe "whole_original_source_term_003_saved_registry"
run_cmd do
  Lean.Elab.Command.liftCoreM do
    let info ← getConstInfo ``elabOriginalSourceTerm
    let .defnInfo definition := info
      | throwError "Original source-term handler has an unexpected declaration kind"
    unless info.levelParams.isEmpty && info.type.consumeMData.isConstOf ``TermElab &&
        !info.type.hasMVar && !info.type.hasLevelMVar && !info.type.hasFVar &&
        !info.type.hasLooseBVars && !definition.value.hasMVar &&
        !definition.value.hasLevelMVar && !definition.value.hasFVar &&
        !definition.value.hasLooseBVars &&
        !definition.value.getUsedConstants.contains ``sorryAx do
      throwError "Original source-term handler lost its exact closed ordinary definition"
    let entries := Lean.Elab.Term.termElabAttribute.getEntries (← getEnv) ``p043WholeOriginalSourceTerm
    unless entries.any (·.declName == ``elabOriginalSourceTerm) do
      throwError "Original source-term handler lacks its named registration"


end P043WholeTwoSupplierInput

set_option linter.unusedSectionVars false
set_option maxErrors 1

/-! Preserved helper module: P043RotationCapTargetLinearity. -/
section P043N04CompactTargetAssemblyPart1


/-! Linearity of both literal physical cap SOURCE producers. The outgoing
restriction inverse and finite quotient inverse keep the same native values. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 300000
set_option maxRecDepth 8192
open Set Function Manifold
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationCapTargetLinearity
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint
open ASDNormalConventions ASDCharacteristicNumbers
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceOpenCollarGluing
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment SourceActualIncomingUnknotCollar001
open Geometry.GG02 Geometry.GG02.Outgoing809 Geometry.GG02.NormalizedFamily809
open Geometry.GG26CanonicalFibre GG40OutgoingAuxiliary Geometry.GG40OutgoingAuxiliary
open P037OriginalFlat P037ActualNative P043RotationOutgoingPhysicalSource
private theorem outgoing_scalar_smul_from_reads {α : Type*} [SMul ℝ α]
    (r : ℝ) {a a' b b' : α} (ha : a=a') (hb : b=b')
    (h : a'=r•b') : a=r•b :=
  ha.trans (h.trans (congrArg (fun x : α => r•x) hb).symm)

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S) (anchor : Circle) (hn : 0<n)
  (w : P037SameWitness.Paired x d n S hn anchor) (D26 : GG26Data x d S hS hAb anchor)
local notation "N" => ActualOutgoingAuxiliaryNativeCap x d n hn
local notation "CS" => P037OutgoingAtlas.chartedSpace x d n hn S anchor w.B
local notation "V" => InitialFibre x d S hS hAb anchor
p043_target_literal_observe "whole_target_original_local_instance_001"
attribute [local instance] KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationCapTargetLinearity.instNormedAddCommGroupInitialFibre_p043RotationWholeTargetMaps
p043_target_literal_observe "whole_target_original_local_instance_002"
attribute [local instance] KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationCapTargetLinearity.instInnerProductSpaceRealInitialFibre_p043RotationWholeTargetMaps
p043_target_literal_observe "whole_target_original_local_instance_003"
attribute [local instance] KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationCapTargetLinearity.instT2SpaceActualOutgoingAuxiliaryNativeCap_p043RotationWholeTargetMaps
local notation "C" => P043OutgoingPhysical.oldCharts x d n hn S anchor w.B hS
local notation "cover" => P043OutgoingPhysical.oldCharts_cover x d n hn S anchor w.B hS
local notation "Cs" => P043OutgoingPhysical.charts x d n hn S anchor w.B hS
local notation "D" => P043OutgoingPhysical.coverData x d n hn S anchor w.B hS
local notation "G" => outgoingCapFiniteDiffeomorph x d S hS anchor hn w.B
local notation "zeroLaw" => P043OutgoingPhysical.base_zero x d n hn S anchor w.B hS
local notation "addLaw" => P043OutgoingPhysical.base_add x d n hn S anchor w.B hS
local notation "orbitLaw" => P043OutgoingPhysical.base_orbit_type x d n hn S anchor w.B hS

variable (delta mu : ℝ)
local notation "OC" => P043OutgoingPhysical.channel x d n hn S hS hAb anchor w.B D26 delta mu
local notation "IC" => P043IncomingPhysicalChannel.channel x d n hn S hS hAb anchor w.B D26 delta mu
local notation "param" => P043RotationOutgoingCapParameter.parameter x d n hn S anchor w.B hS
local notation "OldScalarCore" =>
  P043RotationOutgoingPhysicalSource.QuotientCapCore x d n S hS hAb anchor hn w D26 0

/-! The four orderedTwo/oldTwo linearity declarations are imported from
P043TargetLiteralTwoLinearity with their original public names and types. -/

variable (pos : PositiveNormalConvention S) (hR : ReductionEndCondition S.bundle S.normalReduction)
local notation "os" s => P043RotationOutgoingPhysicalTargetSource.sourceSection
  x d n S hS hAb anchor hn w D26 delta mu pos hR s
local notation "is" s => P043RotationIncomingTargetSource.sourceSection
  n x d S hS hAb anchor hn w pos hR D26 delta mu s

set_option maxHeartbeats 3600000

p043_target_literal_observe "whole_target_original_line_150_outgoing_two_smul"
theorem outgoing_two_smul (c : ℝ) (s : (OC).TargetCore) (q : actual962FullPiece x d n) (z : E4) :
    (p043_whole_original_source_term% "smul_cs").two q z=
      c•(p043_whole_original_source_term% "smul_s").two q z := by
  letI := CS
  apply ContinuousAlternatingMap.ext
  intro v
  have hSmul := p043_whole_two_original_read% "smul_cs"
    (p043_whole_original_source_term% "smul_operand")
  have hs := P043RotationOutgoingPhysicalTargetSource.two_all_slots
    x d n S hS hAb anchor hn w D26 delta mu pos hR s q z v
  have hOld := outgoing_oldTwo_smul x d n S hS hAb anchor hn w D26 delta mu c s
  have hTransport := congrArg
    (fun a : P043RotationOutgoingCapSource.CapCore x d n S hS hAb anchor hn w 2 =>
      P043RotationOutgoingTensorSource.ordered x d n S hS hAb anchor hn w a q z v) hOld
  have hNative := congrArg (fun T : NativeOrdered 4 2 AdjointModel => T v)
    (P043RotationNativeSourceLinearity.ordered_smul x d S hS hAb anchor (𝓡 4) C cover
      (param q) c
      (P043RotationOutgoingPhysicalTargetSource.oldTwo x d n S hS hAb anchor hn w D26 delta mu s) z)
  have hOriginal := hTransport.trans hNative
  simp only [ContinuousAlternatingMap.smul_apply]
  have hPointwise := ContinuousMultilinearMap.smul_apply
    (M := ℝ) (F := NativeOrdered 4 2 AdjointModel)
    (α := Fin 2 → E4) (β := AdjointModel)
    (P043RotationNativeSourceFields.ordered x d S hS hAb anchor (𝓡 4) C cover
      (param q)
      (P043RotationOutgoingPhysicalTargetSource.oldTwo x d n S hS hAb anchor hn w D26 delta mu s) z)
    c v
  have hOriginal := hOriginal.trans hPointwise
  exact outgoing_scalar_smul_from_reads c hSmul hs hOriginal

/- Inspect the actual stored theorem after ordinary declaration/kernel checking.
All nineteen original binders and both exact source terms must match the
accepted scalar law's original context; this guard supplies no proof. -/
p043_target_literal_observe "whole_two_smul_original_full19_source_guard"
run_cmd do
  let scalarInfo ← Lean.getConstInfo ``outgoing_scalar_smul
  let twoInfo ← Lean.getConstInfo ``outgoing_two_smul
  let .thmInfo twoTheorem := twoInfo
    | throwError "Original two-smul API must remain its ordinary theorem"
  unless twoInfo.levelParams == scalarInfo.levelParams &&
      twoInfo.levelParams == [`u] &&
      !twoInfo.type.hasMVar && !twoInfo.type.hasLevelMVar &&
      !twoInfo.type.hasFVar && !twoInfo.type.hasLooseBVars &&
      !twoTheorem.value.hasMVar && !twoTheorem.value.hasLevelMVar &&
      !twoTheorem.value.hasFVar && !twoTheorem.value.hasLooseBVars &&
      !twoTheorem.value.getUsedConstants.contains ``sorryAx do
    throwError "Original two-smul API lost its closed accepted theorem"
  let normalizeLevels : Lean.Expr → Lean.Expr :=
    Lean.Expr.replace fun expression => match expression with
      | .sort level =>
        let normalized := level.normalize
        if normalized == level then none else some (.sort normalized)
      | .const name levels =>
        let normalized := levels.map Lean.Level.normalize
        if normalized == levels then none else some (.const name normalized)
      | _ => none
  let same : Lean.Expr → Lean.Expr → Bool := fun a b =>
    a.consumeMData == b.consumeMData ||
      normalizeLevels a.consumeMData == normalizeLevels b.consumeMData
  let names : Array Lean.Name :=
    #[`x, `d, `n, Lean.Name.anonymous, `S, `hS, `hAb, `anchor, `hn, `w,
      `D26, `delta, `mu, `pos, `hR, `c, `s, `q, `z]
  let mut scalarRest := scalarInfo.type
  let mut twoRest := twoInfo.type
  for index in [:19] do
    let .forallE scalarName scalarDomain scalarBody scalarKind := scalarRest.consumeMData
      | throwError "Accepted original scalar API lost a full19 binder"
    let .forallE twoName twoDomain twoBody twoKind := twoRest.consumeMData
      | throwError "Original two-smul API lost a full19 binder"
    unless scalarKind == twoKind &&
        twoKind == (if index == 3 then .instImplicit else .default) &&
        (index == 3 || (twoName == names[index]! && scalarName == names[index]!)) &&
        same scalarDomain twoDomain do
      throwError "Original two-smul API changed an exact original binder domain/name/kind"
    if index == 3 then
      unless twoDomain.consumeMData.isAppOfArity ``NeZero 3 &&
          twoDomain.consumeMData.getAppArgs[2]!.consumeMData == Lean.Expr.bvar 0 do
        throwError "Original two-smul API changed its original NeZero n"
    scalarRest := scalarBody
    twoRest := twoBody
  let scalarEq := scalarRest.consumeMData.headBeta.consumeMData
  let twoEq := twoRest.consumeMData.headBeta.consumeMData
  unless scalarEq.isAppOfArity ``Eq 3 && twoEq.isAppOfArity ``Eq 3 do
    throwError "Original scalar/two-smul API lost its complete equality"
  let sa := scalarEq.getAppArgs
  let ta := twoEq.getAppArgs
  let sr := sa[2]!.consumeMData.headBeta.consumeMData
  let tr := ta[2]!.consumeMData.headBeta.consumeMData
  unless sr.isAppOfArity ``HSMul.hSMul 6 &&
      tr.isAppOfArity ``HSMul.hSMul 6 &&
      sr.getAppArgs[4]!.consumeMData == Lean.Expr.bvar 3 &&
      tr.getAppArgs[4]!.consumeMData == Lean.Expr.bvar 3 &&
      tr.getAppArgs[0]!.consumeMData.isConstOf ``Real &&
      same tr.getAppArgs[1]! ta[0]! && same tr.getAppArgs[2]! ta[0]! do
    throwError "Original two-smul API changed the output scalar action/carrier"
  for (scalarTerm, twoTerm) in
      #[(sa[1]!, ta[1]!), (sr.getAppArgs[5]!, tr.getAppArgs[5]!)] do
    let scalarField := scalarTerm.consumeMData.headBeta.consumeMData
    let twoField := twoTerm.consumeMData.headBeta.consumeMData
    unless scalarField.isAppOfArity ``P037OriginalSourceSections.SourceSectionShape.scalar 9 &&
        twoField.isAppOfArity ``P037OriginalSourceSections.SourceSectionShape.two 9 do
      throwError "Original two-smul API changed the literal scalar/two field endpoint"
    let sfa := scalarField.getAppArgs
    let tfa := twoField.getAppArgs
    for index in [:9] do
      unless same sfa[index]! tfa[index]! do
        throwError "Original two-smul API changed the source-section context, source, q or z"
  pure ()


end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationCapTargetLinearity

end
end P043N04CompactTargetAssemblyPart1

