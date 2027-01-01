import P043OriginalIncomingPhysicalTarget

namespace P043IncomingPhysicalValueTiming
open Lean
/-- Timing evidence only; this function cannot qualify a declaration. -/
def recordEvent (event : String) (fields : List (String × Json) := []) : IO Unit := do
  pure ()
end P043IncomingPhysicalValueTiming

namespace P043IncomingPhysicalValueDiagnosticObserver
open Lean Elab Command
syntax (name := p043IncomingPhysicalValueObserve) "p043_incoming_physical_value_observe " str command : command
@[command_elab p043IncomingPhysicalValueObserve]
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
    P043IncomingPhysicalValueTiming.recordEvent "observer_return" [
      ("declaration", Lean.toJson label), ("errors", Lean.toJson errors),
      ("warnings", Lean.toJson warnings), ("command_start_ms", Lean.toJson commandStartMs),
      ("command_end_ms", Lean.toJson commandEndMs),
      ("command_elapsed_ms", Lean.toJson (commandEndMs - commandStartMs)),
      ("scope", Lean.toJson "ordinary_command_elaboration_and_kernel_finishing_mixed")]
    pure ()
end P043IncomingPhysicalValueDiagnosticObserver

namespace P043IncomingPhysicalStoredValueType
open Lean Meta Elab Term in
elab "p043_incoming_stored_pointwise_type% " t:term:max : term => do
  let value ← elabTerm t none
  synthesizeSyntheticMVarsNoPostponing
  let value ← instantiateMVars value
  let .const name levels := value.consumeMData
    | throwError "Incoming stored-value header requires an unapplied original constant"
  unless name == ``KnotHolonomy.ContractRevision20261117.SourceForward0306.P043OriginalIncomingPhysicalForward.targetLinear do
    throwError "Incoming stored-value header changed the original map"
  let info ← getConstInfo name
  let .defnInfo original := info
    | throwError "Original incoming targetLinear must be an existing definition"
  unless levels.length == original.levelParams.length do
    throwError "Original incoming universe arity changed"
  let originalType := original.type.instantiateLevelParams original.levelParams levels
  let originalValue := original.value.instantiateLevelParams original.levelParams levels
  if value.hasMVar || originalType.hasMVar || originalValue.hasMVar then
    throwError "Unresolved metavariables in original incoming declaration"
  return ← forallTelescope originalType (fun xs mapType => do
    unless xs.size == 19 do
      throwError "Original incoming targetLinear must retain all nineteen binders"
    unless mapType.getAppFn.isConstOf ``LinearMap && mapType.getAppArgs.size == 11 do
      throwError "Original incoming result is not its stored LinearMap"
    let mapArgs := mapType.getAppArgs
    -- Exactly nineteen beta steps of the existing value, not general reduction.
    let mut appliedValue := originalValue
    for x in xs do
      let .lam _ _ body _ := appliedValue.consumeMData
        | throwError "Original incoming definition lost a stored lambda"
      appliedValue := body.instantiate1 x
    let .letE letName _ letValue letBody _ := appliedValue.consumeMData
      | throwError "Original incoming value lost its hDescent let"
    unless letName == `hDescent do
      throwError "Original incoming value has a different let binding"
    -- The original value has one let and exactly two explicit id applications.
    let mut rhsMap := letBody.instantiate1 letValue
    for _ in [:2] do
      unless rhsMap.consumeMData.isAppOfArity ``id 2 do
        throwError "Original incoming value changed an explicit id wrapper"
      rhsMap := rhsMap.consumeMData.getAppArgs[1]!
    unless rhsMap == letValue && rhsMap.getAppFn.isConstOf
        ``KnotHolonomy.ContractRevision20261117.SourceForward0306.P043CoreCapCylinderRefinementTargetMonoid.descendLinear &&
        rhsMap.getAppArgs.size == 39 do
      throwError "Original incoming value is not its exact thirty-nine-argument descent"
    let lhsMap := mkAppN (mkConst name levels) xs
    -- These are the pinned ordinary LinearMap.toAddHom/AddHom.toFun projections.
    -- No new operation instance, class search, proof term or declaration is built.
    withLocalDeclD `s mapArgs[5]! fun s => do
      let lhs := mkApp (.proj ``AddHom 0 (.proj ``LinearMap 0 lhsMap)) s
      let rhs := mkApp (.proj ``AddHom 0 (.proj ``LinearMap 0 rhsMap)) s
      let equality ← mkEq lhs rhs
      let type ← mkForallFVars (xs.push s) equality (usedOnly := false)
      if type.hasMVar || type.hasFVar || type.hasLooseBVars then
        throwError "Incoming stored-value equality is not a closed twenty-binder type"
      return type) (cleanupAnnotations := false)
end P043IncomingPhysicalStoredValueType


/-! The actual incoming A-to-cylinder source column on the literal N01
physical quotient channel, with the unchanged signed original core. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 300000
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043OriginalIncomingPhysicalForward
open KnotHolonomy.ContractRevision20261109.SourceActualCapSphereRegularity (SphereTimeModel)
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment
open Geometry.GG26CanonicalFibre Geometry.GG41Original
open P037OriginalFlat P037SameWitness P037ActualNative P039FlatSignedSource
open KnotHolonomy.P002I02 KnotHolonomy.P036OriginalNativePhysicalCore
open KnotHolonomy.FullContracts20261013.ASDCharacteristicNumbers
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : AbelianBoundary S) (pos : ASDNormalConventions.PositiveNormalConvention S)
  (anchor : Circle) (hR : ReductionEndCondition S.bundle S.normalReduction)
  (tau : capAttachmentTimeOpen x d) (hn : 0<n) (w : Paired x d n S hn anchor)
  (D26 : GG26Data x d S hS hAb anchor)
local notation "J" => SphereTimeModel
local notation "C" => P043IncomingCylinderAtlas.oldCharts
local notation "cv" => P043IncomingCylinderAtlas.oldCharts_cover
local notation "F" => incomingCylinderFiniteDiffeomorph n
local notation "channel" => P043IncomingCylinderChannel.channel x d n hn S hS hAb anchor w.B D26

-- Exact value of the existing qualified physical target map; no new map is defined.
section

p043_incoming_physical_value_observe "incoming_stored_value_theorem"
theorem targetLinear_value :
    p043_incoming_stored_pointwise_type% (@targetLinear.{u}) := by
  run_tac do
    P043IncomingPhysicalValueTiming.recordEvent "body_begin"
    pure ()
  intro x d n inst S hS hAb pos anchor hR tau hn w D26 Ra R2 R0 delta mu s
  run_tac do
    P043IncomingPhysicalValueTiming.recordEvent "rfl_begin"
    pure ()
  rfl
  run_tac do
    P043IncomingPhysicalValueTiming.recordEvent "rfl_return"
    pure ()

p043_incoming_physical_value_observe "incoming_stored_value_exact_spine_guard"
run_cmd do
  let originalInfo ← Lean.getConstInfo ``targetLinear
  let .defnInfo original := originalInfo
    | throwError "Original incoming map is no longer a definition"
  let theoremInfo ← Lean.getConstInfo ``targetLinear_value
  let .thmInfo theoremValue := theoremInfo
    | throwError "Incoming value equality is not an ordinary theorem"
  unless theoremValue.levelParams == original.levelParams do
    throwError "Incoming value equality changed original universe parameters"
  let mut originalType := original.type
  let mut actualType := theoremValue.type
  let mut originalValue := original.value
  let mut rows : Array Lean.Json := #[]
  for idx in [:19] do
    let .forallE originalName originalDomain originalBody originalBI := originalType.consumeMData
      | throwError "Original incoming map has fewer than nineteen binders"
    let .forallE actualName actualDomain actualBody actualBI := actualType.consumeMData
      | throwError "Incoming value equality lost an original binder"
    unless actualName == originalName && actualDomain == originalDomain && actualBI == originalBI do
      throwError "Incoming value equality changed a complete original binder"
    let .lam _ _ valueBody _ := originalValue.consumeMData
      | throwError "Original incoming value lost a lambda"
    rows := rows.push (Lean.Json.mkObj [
      ("index", Lean.toJson idx), ("name", Lean.toJson actualName.toString),
      ("binder_info", Lean.toJson (reprStr actualBI)),
      ("domain_hash", Lean.toJson (toString actualDomain.hash))])
    originalType := originalBody
    actualType := actualBody
    originalValue := valueBody
  unless originalType.getAppFn.isConstOf ``LinearMap && originalType.getAppArgs.size == 11 do
    throwError "Original incoming stored result changed"
  let mapArgs := originalType.getAppArgs
  let .forallE inputName inputType result inputBI := actualType.consumeMData
    | throwError "Incoming value equality is missing the twentieth input binder"
  unless inputName == `s && inputBI == Lean.BinderInfo.default && inputType == mapArgs[5]! do
    throwError "Incoming value equality changed the exact original input carrier"
  let .letE letName _ letValue letBody _ := originalValue.consumeMData
    | throwError "Original incoming value no longer has its hDescent let"
  unless letName == `hDescent do
    throwError "Original incoming hDescent name changed"
  let mut rhsMap := letBody.instantiate1 letValue
  for _ in [:2] do
    unless rhsMap.consumeMData.isAppOfArity ``id 2 do
      throwError "Original incoming explicit id spine changed"
    rhsMap := rhsMap.consumeMData.getAppArgs[1]!
  unless rhsMap == letValue && rhsMap.getAppFn.isConstOf
      ``P043CoreCapCylinderRefinementTargetMonoid.descendLinear && rhsMap.getAppArgs.size == 39 do
    throwError "Original incoming descent value or arguments changed"
  let mut args : Array Lean.Expr := #[]
  for idx in [:19] do
    args := args.push (.bvar (19 - idx))
  let lhsMap := Lean.mkAppN (Lean.mkConst original.name
    (original.levelParams.map Lean.Level.param)) args
  let rhsMapUnderInput := rhsMap.liftLooseBVars 0 1
  let lhs := Lean.mkApp (.proj ``AddHom 0 (.proj ``LinearMap 0 lhsMap)) (.bvar 0)
  let rhs := Lean.mkApp (.proj ``AddHom 0 (.proj ``LinearMap 0 rhsMapUnderInput)) (.bvar 0)
  let result := result.consumeMData
  unless result.getAppFn.isConstOf ``Eq && result.getAppArgs.size == 3 do
    throwError "Incoming value equality has extra binders or is not an equality"
  let equalityArgs := result.getAppArgs
  unless equalityArgs[0]! == (mapArgs[6]!).liftLooseBVars 0 1 &&
      equalityArgs[1]! == lhs && equalityArgs[2]! == rhs do
    throwError "Incoming value equality changed its exact original carrier or endpoints"
  pure ()

-- The exact literal twenty-binder consumer check is retained in
-- P043OriginalIncomingPhysicalTargetValueLiteralAudit.lean and remains a final gate.



end
#print axioms targetLinear_value
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043OriginalIncomingPhysicalForward
