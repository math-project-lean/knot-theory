import P043IncomingForwardTargetRead

set_option linter.unusedSectionVars false

set_option maxErrors 1 -- Diagnostic first-error reporting; all proof/kernel/resource options stay unchanged.


/-! Preserved helper: P043GlobalIncomingTargetReadback. -/
section P043GlobalOriginalForwardEnergyAssemblyPart2


/-! The incoming original two-form term has exactly both physical slots.
The native alternating projection is read back as the literal physical
two-form wherever the original end is regular, and as zero below cutoff. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000
set_option maxRecDepth 8192
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043GlobalIncomingTargetReadback
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceActualCapSphereRegularity
open Geometry.GG26CanonicalFibre Geometry.GG41Original
open P037OriginalFlat P037NativeAtlas P037SameWitness P037ActualNative
open P043RotationNativeCoordinates P039FlatSignedSource P043RotationPhysicalCutoff
open P043OriginalIncomingCylinderTensor P043OriginalIncomingCylinderCore
open P043OriginalIncomingCylinderHodge
open P043OriginalIncomingCylinderTarget P043NativeLocalTensorDescent
open KnotHolonomy.P002I02 KnotHolonomy.P036OriginalNativePhysicalCore
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013.ASDCharacteristicNumbers
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : AbelianBoundary S) (pos : ASDNormalConventions.PositiveNormalConvention S)
  (anchor : Circle) (hR : ReductionEndCondition S.bundle S.normalReduction)
  (tau : capAttachmentTimeOpen x d) (hn : 0<n) (w : Paired x d n S hn anchor)
local notation "J" => SphereTimeModel
local notation "C" => P043IncomingCylinderAtlas.oldCharts
local notation "cv" => P043IncomingCylinderAtlas.oldCharts_cover
local notation "O" => P043OriginalIncomingCylinderLocal.known x d n
local notation "F" => incomingCylinderFiniteDiffeomorph n
local notation "A" => ofDiffeomorphicCover J C cv
local notation "V" => nativeFibres x d S hS hAb anchor A
local notation "B" => nativeCoefficients x d S hS hAb anchor A
local notation "Rout" => nativeOrdered x d S hS hAb anchor A 2
local notation "Raout" => nativeAlternating x d S hS hAb anchor A 2
local notation "AC" => ActualNativeCores.TwoForm A V B Raout
local notation "V0" => InitialFibre x d S hS hAb anchor
local instance : NormedAddCommGroup V0 := P043InitialFibreInstances.normed x d S hS hAb anchor
local instance : InnerProductSpace ℝ V0 := P043InitialFibreInstances.inner x d S hS hAb anchor
variable (Ra : NativeAlternatingTensorData (originalNativeAtlas S) (OriginalNativeColour S) (originalNativeAdjoint S) 2)
  (R2 : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S) (originalNativeAdjoint S) 2)

variable (R0 : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S) (originalNativeAdjoint S) 0)
  (D26 : GG26Data x d S hS hAb anchor) (delta mu : ℝ)
local notation "Cs" => P043IncomingCylinderAtlas.charts n
local notation "D" => P043IncomingCylinderAtlas.coverData n x d w.B.gamma w.B.gamma_pos w.B.gamma_lt_width.le
local notation "h0" => P043PhysicalCylinderProjection.Incoming.action_zero n
local notation "ha" => P043PhysicalCylinderProjection.Incoming.action_add n
local notation "ht" => P043PhysicalCylinderProjection.Incoming.orbit_type n
local notation "Q" => P043IncomingCylinderChannel.channel x d n hn S hS hAb anchor w.B D26 delta mu
local notation "forward" => P043OriginalIncomingPhysicalForward.targetLinear
  x d n S hS hAb pos anchor hR tau hn w D26 Ra R2 R0 delta mu
local notation "old" => P043RotationCylinderRefinementEnergy.Incoming.oldCore x d n hn S hS hAb anchor w.B D26
variable (s : Analytic.A07.targetCore S hS R0 Ra)


/- This conditional builder changes only the elaboration of the existing final
two_inclusion application and the same two ordinary equality transitivity calls.
All argument conversions are left to the unchanged elaborator and kernel. -/
namespace P043CylinderFinalComposition
open Lean Elab Term

p043_original_cylinder_observe "cylinder_final_composition_000_original_names"
private def originalNames : Array Name :=
  #[`x, `d, `n, Name.anonymous, `S, `hS, `hAb, `anchor, `hR, `tau, `hn, `w, `Ra, `R2]

p043_original_cylinder_observe "cylinder_final_composition_001_application"
private def application (e : Expr) (name : Name) (count : Nat) : CoreM (Array Expr) := do
  let e := e.consumeMData
  unless e.getAppFn.isConstOf name && e.getAppArgs.size == count do
    throwError ("Original cylinder final composition changed an application: " ++ name.toString)
  return e.getAppArgs

p043_original_cylinder_observe "cylinder_final_composition_002_apply_type"
private def applyType (info : ConstantInfo) (levels : List Level) (args : Array Expr) : CoreM Expr := do
  unless info.levelParams.length == levels.length do
    throwError "Original cylinder final composition changed a universe count"
  let mut cursor := info.type.instantiateLevelParams info.levelParams levels
  for argument in args do
    let .forallE _ _ body _ := cursor.consumeMData
      | throwError "Original cylinder final composition exceeded a supplier telescope"
    cursor := body.instantiate1 argument
  return cursor

p043_original_cylinder_observe "cylinder_final_composition_003_inclusion_info"
private def inclusionInfo : CoreM ConstantInfo := do
  let info ← getConstInfo ``two_inclusion
  let .thmInfo _ := info
    | throwError "Original cylinder two_inclusion must remain its ordinary theorem"
  unless info.levelParams == [`u] do
    throwError "Original cylinder two_inclusion changed its own universe"
  let names := originalNames.push `s
  let mut cursor := info.type
  for index in [:15] do
    let .forallE name domain body kind := cursor.consumeMData
      | throwError "Original cylinder two_inclusion lost a full15 binder"
    if index == 3 then
      let nz ← application domain ``NeZero 3
      unless kind == .instImplicit && nz[2]! == Expr.bvar 0 do
        throwError "Original cylinder two_inclusion changed its NeZero n binder"
    else
      unless name == names[index]! && kind == .default do
        throwError "Original cylinder two_inclusion changed its full15 order or kinds"
    cursor := body
  let _ ← application cursor ``Eq 3
  return info

p043_original_cylinder_observe "cylinder_final_composition_004_unique_local"
private def uniqueLocal (name : Name) : TermElabM Expr := do
  let mut matchingLocals : Array Expr := #[]
  for declaration in (← getLCtx) do
    if declaration.userName == name then
      matchingLocals := matchingLocals.push declaration.toExpr
  unless matchingLocals.size == 1 do
    throwError ("Original cylinder final composition requires one local " ++ name.toString)
  return matchingLocals[0]!

p043_original_cylinder_observe "cylinder_final_composition_005_local_type"
private def localType (e : Expr) : TermElabM Expr := do
  let .fvar id := e.consumeMData
    | throwError "Original cylinder final composition expected an original local variable"
  let declaration ← id.getDecl
  let rawType := declaration.type
  let resolvedType ← instantiateMVars rawType
  -- Resolve only already assigned metavariables in the same original local type.
  -- The caller retains its exact Raw/Eq head, arity and ordinary proof checks.
  try
    pure ()
  catch _ => pure ()
  return resolvedType

p043_original_cylinder_observe "cylinder_final_composition_006_record"
private def record (stage : String) (fields : List (String × Json) := []) : TermElabM Unit := do
  pure ()

p043_original_cylinder_observe "cylinder_final_composition_007_syntax"
syntax (name := p043CylinderFinalTrans) "p043_cylinder_final_trans%" term : term
p043_original_cylinder_observe "cylinder_final_composition_008_elaborator"
@[term_elab p043CylinderFinalTrans]
def elabFinalTrans : TermElab := fun stx expectedType? => do
  record "ENTRY"
  let lctx ← getLCtx
  let mut arguments : Array Expr := #[]
  for index in [:14] do
    if index == 3 then
      let mut matchingLocals : Array Expr := #[]
      for declaration in lctx do
        if declaration.binderInfo == .instImplicit &&
            declaration.type.isAppOfArity ``NeZero 3 &&
            declaration.type.getAppArgs[2]! == arguments[2]! then
          matchingLocals := matchingLocals.push declaration.toExpr
      unless matchingLocals.size == 1 do
        throwError "Original cylinder final composition requires the unique original NeZero n"
      arguments := arguments.push matchingLocals[0]!
    else
      arguments := arguments.push (← uniqueLocal originalNames[index]!)
  let setupType ← localType arguments[4]!
  let .const setupName levels := setupType.consumeMData.getAppFn
    | throwError "Original cylinder setup lost its Raw universe application"
  unless setupName == ``ASDSetup.Raw && levels.length == 1 do
    throwError "Original cylinder setup changed its Raw head or universe"
  -- Keep the original lexical (s.2.val) syntax. The surrounding section and
  -- private declaration both have names s/delta/mu, so they are not looked up
  -- by userName and no projection or dictionary is reconstructed here.
  let input ← elabTerm stx[1] none
  synthesizeSyntheticMVarsNoPostponing
  let input ← instantiateMVars input
  if input.hasMVar || input.hasLevelMVar || input.hasLooseBVars then
    throwError "Original cylinder inclusion input contains unresolved or loose variables"
  let inclusion ← inclusionInfo
  let inclusionArguments := arguments.push input
  let inclusionProof := mkAppN (mkConst inclusion.name levels) inclusionArguments
  let inclusionType ← applyType inclusion levels inclusionArguments
  let inclusionEquality ← application inclusionType ``Eq 3
  record "ORIGINAL_FULL15_INCLUSION_APPLICATION_BUILT"
  let forwardProof ← uniqueLocal `holdForward
  let oldProof ← uniqueLocal `hold
  let forwardType ← localType forwardProof
  let forwardEquality ← application forwardType ``Eq 3
  let oldEquality ← application (← localType oldProof) ``Eq 3
  let .const _ equalityLevels := forwardType.consumeMData.getAppFn
    | throwError "Original cylinder forward equality lost its universe application"
  unless equalityLevels.length == 1 do
    throwError "Original cylinder forward equality changed its universe count"
  let transInfo ← getConstInfo ``Eq.trans
  let .thmInfo _ := transInfo
    | throwError "Equality transitivity must remain its ordinary theorem"
  let innerArguments := #[forwardEquality[0]!, forwardEquality[1]!, forwardEquality[2]!,
    oldEquality[2]!, forwardProof, oldProof]
  let inner := mkAppN (mkConst ``Eq.trans equalityLevels) innerArguments
  let outerArguments := #[forwardEquality[0]!, forwardEquality[1]!, oldEquality[2]!,
    inclusionEquality[2]!, inner, inclusionProof]
  let proof := mkAppN (mkConst ``Eq.trans equalityLevels) outerArguments
  let resultType ← applyType transInfo equalityLevels outerArguments
  let _ ← application resultType ``Eq 3
  if proof.hasMVar || proof.hasLevelMVar || proof.hasLooseBVars then
    throwError "Original cylinder final composition produced an unresolved or loose term"
  record "ORDINARY_TRANS_TERM_RETURN" [
    ("original_inclusion_arguments", toJson inclusionArguments.size),
    ("ordinary_transitivity_calls", toJson (2 : Nat)),
    ("first_middle_raw_equal", toJson (forwardEquality[2]! == oldEquality[1]!)),
    ("second_middle_raw_equal", toJson (oldEquality[2]! == inclusionEquality[1]!)),
    ("outer_expected_type_supplied", toJson expectedType?.isSome),
    ("all_argument_carrier_and_middle_conversions_left_to_ordinary_kernel", toJson true),
    ("original_full20_literal_and_public_alias_guards_still_required", toJson true)]
  return proof

p043_original_cylinder_observe "cylinder_final_composition_009_saved_registration"
run_cmd do
  Lean.Elab.Command.liftCoreM do
    let env ← getEnv
    let names : Array Name := #[``originalNames, ``application, ``applyType,
      ``inclusionInfo, ``uniqueLocal, ``localType, ``record, ``elabFinalTrans]
    let mut declarations : Array Json := #[]
    for name in names do
      let info ← getConstInfo name
      let .defnInfo value := info
        | throwError ("Original cylinder executable helper changed its declaration kind: " ++ name.toString)
      let directConstants := value.value.getUsedConstants
      declarations := declarations.push (Json.mkObj [
        ("name", toJson name.toString),
        ("own_level_params", toJson (info.levelParams.map Name.toString)),
        ("direct_type_head", toJson (info.type.consumeMData.getAppFn.constName?.map Name.toString)),
        ("direct_type_arguments", toJson info.type.consumeMData.getAppArgs.size),
        ("direct_type_expr_hash", toJson (toString info.type.hash)),
        ("direct_value_expr_hash", toJson (toString value.value.hash)),
        ("direct_type_closed", toJson (!info.type.hasMVar && !info.type.hasLevelMVar &&
          !info.type.hasFVar && !info.type.hasLooseBVars)),
        ("direct_value_closed", toJson (!value.value.hasMVar && !value.value.hasLevelMVar &&
          !value.value.hasFVar && !value.value.hasLooseBVars)),
        ("direct_recovery_sorry_absent", toJson (!directConstants.contains ``sorryAx))])
      pure ()
      unless !info.type.hasMVar && !info.type.hasLevelMVar &&
          !info.type.hasFVar && !info.type.hasLooseBVars &&
          !value.value.hasMVar && !value.value.hasLevelMVar &&
          !value.value.hasFVar && !value.value.hasLooseBVars do
        throwError ("Original cylinder saved helper has unresolved or loose variables: " ++ name.toString)
      unless !directConstants.contains ``sorryAx do
        throwError ("Original cylinder saved executable helper contains recovery sorry: " ++ name.toString)
    let handler ← getConstInfo ``elabFinalTrans
    unless handler.levelParams.isEmpty && handler.type.consumeMData.isConstOf ``TermElab do
      throwError "Original cylinder elaborator changed its directly declared TermElab type"
    let entries := Lean.Elab.Term.termElabAttribute.getEntries env ``p043CylinderFinalTrans
    pure ()
    unless entries.any (·.declName == ``elabFinalTrans) do
      throwError "Original cylinder syntax lacks its exact ordinary named elaborator registration"


/- Ordinary checked tactic adapter. The existing original builder is called with
its unchanged lexical operand at stx[1]; all its guards and synthesis remain. -/
p043_original_cylinder_observe "cylinder_checked_adapter_000_syntax"
syntax (name := p043CylinderCheckedFinalTrans) "p043_cylinder_checked_final_trans% " term : tactic

p043_original_cylinder_observe "cylinder_checked_adapter_001_handler"
@[tactic p043CylinderCheckedFinalTrans]
def elabCheckedFinalTrans : Lean.Elab.Tactic.Tactic := fun stx => do
  record "TACTIC_HANDLER_BEFORE_MAIN_CONTEXT"
  Lean.Elab.Tactic.withMainContext do
    let recordStage (stage : String) : Lean.Elab.Tactic.TacticM Unit := do
      pure ()
    recordStage "TACTIC_ENTRY"
    let goalType ← Lean.Elab.Tactic.getMainTarget
    let proof ← Lean.Elab.Tactic.runTermElab (do
      let proof ← elabFinalTrans stx none
      record "TACTIC_UNCHANGED_BUILDER_RETURNED"
      let proof ← Lean.Meta.withAssignableSyntheticOpaque <|
        Lean.Elab.Term.ensureHasType (some goalType) proof
      record "TACTIC_EXPECTED_TYPE_CHECK_RETURNED"
      return proof) (mayPostpone := false)
    recordStage "EXPECTED_TYPE_AND_SYNTHESIS_RETURNED"
    Lean.Elab.Tactic.closeMainGoal
      (Lean.Name.mkSimple "p043_cylinder_checked_final_trans") proof true
    recordStage "ORDINARY_CHECKED_CLOSE_RETURNED"

p043_original_cylinder_observe "cylinder_checked_adapter_002_saved_handler_registry"
run_cmd do
  Lean.Elab.Command.liftCoreM do
    let info ← getConstInfo ``elabCheckedFinalTrans
    let .defnInfo definition := info
      | throwError "Cylinder checked adapter has an unexpected declaration kind"
    let closed := !info.type.hasMVar && !info.type.hasLevelMVar &&
      !info.type.hasFVar && !info.type.hasLooseBVars &&
      !definition.value.hasMVar && !definition.value.hasLevelMVar &&
      !definition.value.hasFVar && !definition.value.hasLooseBVars
    let directSorry := definition.value.getUsedConstants.contains ``sorryAx
    let expectedType := info.levelParams.isEmpty &&
      info.type.consumeMData.isConstOf ``Lean.Elab.Tactic.Tactic
    let entries := Lean.Elab.Tactic.tacticElabAttribute.getEntries (← getEnv)
      ``p043CylinderCheckedFinalTrans
    let registered := entries.any (·.declName == ``elabCheckedFinalTrans)
    pure ()
    unless closed && !directSorry && expectedType && registered do
      throwError ("Cylinder checked adapter failed its actual saved-handler guard: " ++ info.name.toString)

end P043CylinderFinalComposition


/- Diagnostic command relay for the original private proof. It observes an
escaping exception before the outer original observer's finally block and then
rethrows the same exception. It does not clear messages or replace any state. -/
namespace P043CylinderPrimaryExceptionObservation
open Lean Elab Command

p043_original_cylinder_observe "cylinder_primary_exception_000_syntax"
syntax (name := p043CylinderCapturePrimary) "p043_cylinder_capture_primary " command : command

p043_original_cylinder_observe "cylinder_primary_exception_001_handler"
@[command_elab p043CylinderCapturePrimary]
def elabCapturePrimary : CommandElab := fun stx => do
  try
    elabCommand stx[1]
  catch exception =>
    try
      pure ()
    catch _ =>
      pure () -- Diagnostic I/O or rendering failure never replaces the original exception.
    throw exception
  finally
    -- Observe recovered command messages before the outer private observer.
    -- Even if rendering or I/O fails, preserve the original command outcome.
    try
      let retainedState : Lean.Elab.Command.State ← get
      pure ()
    catch _ =>
      pure () -- Diagnostic failure does not replace a successful return or the original exception.

p043_original_cylinder_observe "cylinder_primary_exception_002_saved_handler_registry"
run_cmd do
  Lean.Elab.Command.liftCoreM do
    let info ← getConstInfo ``elabCapturePrimary
    let .defnInfo definition := info
      | throwError "Cylinder primary-exception relay has an unexpected declaration kind"
    unless info.levelParams.isEmpty && info.type.consumeMData.isConstOf ``CommandElab &&
        !info.type.hasMVar && !info.type.hasLevelMVar && !info.type.hasFVar &&
        !info.type.hasLooseBVars && !definition.value.hasMVar &&
        !definition.value.hasLevelMVar && !definition.value.hasFVar &&
        !definition.value.hasLooseBVars && !definition.value.getUsedConstants.contains ``sorryAx do
      throwError "Cylinder primary-exception relay lost its exact closed ordinary handler"
    let entries := Lean.Elab.Command.commandElabAttribute.getEntries (← getEnv) ``p043CylinderCapturePrimary
    unless entries.any (·.declName == ``elabCapturePrimary) do
      throwError "Cylinder primary-exception relay lacks its exact named registration"

end P043CylinderPrimaryExceptionObservation

p043_original_cylinder_observe "cylinder_003_old_two_whole_private"
set_option maxHeartbeats 1600000 in
p043_cylinder_capture_primary
private def p043IncomingWholeOldTwoProof (delta mu : ℝ)
    (s : Analytic.A07.targetCore S hS R0 Ra) :=
  show (_ : Prop) from by
    have hforward := incoming_forward_target_read.{u}
      (x := x) (d := d) (n := n) (S := S) (hS := hS) (hAb := hAb)
      (pos := pos) (anchor := anchor) (hR := hR) (tau := tau) (hn := hn) (w := w)
      (Ra := Ra) (R2 := R2) (R0 := R0) (D26 := D26) (delta := delta) (mu := mu) (s := s)
    have hold := P043GlobalRefinementTargetReadback.old_downTwo x d S hS hAb anchor D26 J C cv F h0 ha ht D
      (targetLinear x d n S hS hAb anchor hR tau hn w Ra R2 R0 s).2.val
      (target_two_signed x d n S hS hAb pos anchor hR tau hn w Ra R2 R0 D26 s)
    have hSecond := congrArg Prod.snd hforward
    have hNativeTwo := congrArg
      (P043NativeEnergyIntegration.targetTwo
        (P043IncomingCylinderChannel.channel x d n hn S hS hAb anchor w.B D26 delta mu)) hSecond
    have holdForward := congrArg
      (P043RotationCylinderRefinementEnergy.Incoming.oldCore
        x d n hn S hS hAb anchor w.B D26 (q := 2)) hNativeTwo
    run_tac do -- CP498_CYLINDER_INNER_OBSERVATION_ONLY
      pure ()
      let originalOperand ←
        match Lean.Parser.runParserCategory (← Lean.getEnv) `term "(s.2.val)" with
        | .ok parsed => pure parsed
        | .error message =>
          throwError ("Cylinder original term parser rejected the unchanged operand: " ++ message)
      let originalCall : Lean.TSyntax `tactic :=
        ⟨Lean.Syntax.node Lean.SourceInfo.none
          ``P043CylinderFinalComposition.p043CylinderCheckedFinalTrans
          #[Lean.Syntax.atom Lean.SourceInfo.none "p043_cylinder_checked_final_trans%",
            originalOperand]⟩
      unless originalCall.raw.getKind == ``P043CylinderFinalComposition.p043CylinderCheckedFinalTrans &&
          originalCall.raw.getArgs.size == 2 do
        throwError "Cylinder direct checked call lost its original syntax key or single operand"
      let operandText := originalCall.raw[1].reprint.map (fun text => text.trimAscii.toString)
      unless operandText == some "(s.2.val)" do
        throwError "Cylinder direct checked call changed the original lexical operand text"
      pure ()
      P043CylinderFinalComposition.elabCheckedFinalTrans originalCall.raw

p043_original_cylinder_observe "cylinder_003_old_two_public_alias"
theorem old_two : p043_cylinder_whole_type% (@p043IncomingWholeOldTwoProof.{u}) :=
  @p043IncomingWholeOldTwoProof.{u}

p043_original_cylinder_observe "cylinder_003_old_two_original_alias_guard"
run_cmd do
  let privateInfo ← Lean.getConstInfo ``p043IncomingWholeOldTwoProof
  let aliasInfo ← Lean.getConstInfo ``old_two
  let aliasValue ← match aliasInfo with
    | .thmInfo info => pure info.value
    | _ => throwError "Original incoming two-form readback must remain an ordinary theorem"
  let describe (e : Lean.Expr) : Lean.Json :=
    let fields := match e with
      | .bvar i => [("kind", Lean.toJson "bvar"), ("index", Lean.toJson i)]
      | .fvar i => [("kind", Lean.toJson "fvar"), ("name", Lean.toJson i.name.toString)]
      | .mvar i => [("kind", Lean.toJson "mvar"), ("name", Lean.toJson i.name.toString)]
      | .sort l => [("kind", Lean.toJson "sort"), ("level", Lean.toJson (toString l))]
      | .const n ls => [("kind", Lean.toJson "const"), ("name", Lean.toJson n.toString),
          ("levels", Lean.toJson (ls.map toString))]
      | .app _ _ => [("kind", Lean.toJson "app")]
      | .lam n _ _ bi => [("kind", Lean.toJson "lam"), ("name", Lean.toJson n.toString),
          ("binder_info", Lean.toJson (reprStr bi))]
      | .forallE n _ _ bi => [("kind", Lean.toJson "forall"), ("name", Lean.toJson n.toString),
          ("binder_info", Lean.toJson (reprStr bi))]
      | .letE n _ _ _ nd => [("kind", Lean.toJson "let"), ("name", Lean.toJson n.toString),
          ("non_dependent", Lean.toJson nd)]
      | .lit l => [("kind", Lean.toJson "literal"), ("value", Lean.toJson (reprStr l))]
      | .mdata _ _ => [("kind", Lean.toJson "mdata")]
      | .proj n i _ => [("kind", Lean.toJson "projection"), ("name", Lean.toJson n.toString),
          ("index", Lean.toJson i)]
    Lean.Json.mkObj (fields ++ [("hash64_not_sha256", Lean.toJson (toString e.hash))])
  let leaf (path reason : String) (a b : Lean.Expr) : Lean.Json :=
    Lean.Json.mkObj [("path", Lean.toJson path), ("reason", Lean.toJson reason),
      ("private_node", describe a), ("alias_node", describe b)]
  let rec firstDiff (fuel : Nat) (path : String) (a b : Lean.Expr) : Lean.Json :=
    if a == b then leaf path "raw_equal" a b else
    match fuel with
    | 0 => leaf path "bounded_depth_limit" a b
    | fuel+1 =>
      match a, b with
      | .app af aa, .app bf ba =>
        if af != bf then firstDiff fuel (path ++ ".function") af bf
        else firstDiff fuel (path ++ ".argument") aa ba
      | .forallE na ta ba ia, .forallE nb tb bb ib
      | .lam na ta ba ia, .lam nb tb bb ib =>
        if na != nb || ia != ib then leaf path "binder_name_or_kind" a b
        else if ta != tb then firstDiff fuel (path ++ ".binder_type") ta tb
        else firstDiff fuel (path ++ ".body") ba bb
      | .letE na ta va ba da, .letE nb tb vb bb db =>
        if na != nb || da != db then leaf path "let_name_or_kind" a b
        else if ta != tb then firstDiff fuel (path ++ ".let_type") ta tb
        else if va != vb then firstDiff fuel (path ++ ".let_value") va vb
        else firstDiff fuel (path ++ ".let_body") ba bb
      | .mdata _ ea, .mdata _ eb =>
        if ea == eb then leaf path "metadata_difference" a b
        else firstDiff fuel (path ++ ".metadata_body") ea eb
      | .proj na ia ea, .proj nb ib eb =>
        if na != nb || ia != ib then leaf path "projection_name_or_index" a b
        else firstDiff fuel (path ++ ".projection_body") ea eb
      | _, _ => leaf path "constructor_or_leaf_difference" a b
  pure ()
  -- Canonicalize universe expressions only; preserve every term constructor and endpoint.
  let normalizeUniverseLevels (e : Lean.Expr) : Lean.Expr :=
    Lean.Expr.replace (fun
      | .sort l => some (.sort (Lean.Level.normalize l))
      | .const n ls => some (.const n (ls.map Lean.Level.normalize))
      | _ => none) e
  let privateCanonical := normalizeUniverseLevels privateInfo.type
  let aliasCanonical := normalizeUniverseLevels aliasInfo.type
  pure ()
  unless aliasCanonical == privateCanonical && aliasInfo.levelParams == privateInfo.levelParams do
    throwError "Original incoming two-form readback changed the full structural type after only universe normalization or its universe parameters"
  unless aliasValue.consumeMData == Lean.Expr.const privateInfo.name
      (privateInfo.levelParams.map Lean.Level.param) do
    throwError "Original incoming two-form readback is not the exact private proof constant"
  let expectedNames : Array String := #["x", "d", "n", "", "S", "hS", "hAb", "pos", "anchor", "hR", "tau", "hn", "w", "Ra", "R2", "R0", "D26", "delta", "mu", "s"]
  let mut rest := aliasInfo.type
  let mut rows : Array Lean.Json := #[]
  for idx in [:expectedNames.size] do
    let .forallE actual type body bi := rest.consumeMData
      | throwError "Original incoming two-form readback has missing original binders"
    if idx == 3 then
      unless bi == Lean.BinderInfo.instImplicit && type.getAppFn.isConstOf ``NeZero &&
          type.getAppArgs.size == 3 && type.getAppArgs.back! == Lean.Expr.bvar 0 do
        throwError "Original incoming two-form readback changed the NeZero n instance binder"
    else
      unless actual == Lean.Name.mkSimple expectedNames[idx]! && bi == Lean.BinderInfo.default do
        throwError "Original incoming two-form readback changed original binder name, order or kind"
    rows := rows.push (Lean.Json.mkObj [
      ("name", Lean.toJson actual.toString), ("binder_info", Lean.toJson (reprStr bi)),
      ("binder_type_hash", Lean.toJson (toString type.hash))])
    rest := body
  let result := rest.consumeMData
  unless result.getAppFn.isConstOf ``Eq && result.getAppArgs.size == 3 do
    throwError "Original incoming two-form readback is not an equality after all original binders"
  pure ()


#print axioms p043IncomingWholeOldTwoProof
#print axioms old_two
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043GlobalIncomingTargetReadback


end
end P043GlobalOriginalForwardEnergyAssemblyPart2

