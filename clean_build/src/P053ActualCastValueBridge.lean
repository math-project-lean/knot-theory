/- P053 proof-producing adaptation of the preserved pinned-source reference
   deps/P037_source/P037ActualCastNeutralBridgeProof.lean.
   Reference source SHA256: ae936793fddec1a5dc30ef01e06926f9a82f39f32f581fa288bc6686afe7854a.
   No parent object is imported, replaced, or rebuilt by this module. -/
import Lean.Elab.Tactic.ElabTerm
import Lean.Elab.ElabRules
import Lean.Util.FindExpr
import Mathlib.Data.FunLike.Basic

/-! Build value transport from the actual stored Eq.rec with dictionaries
inferred from J : original isoFamily q, retaining every original public input
and endpoint. The existing free-h/free-map proof is supplied in full.
The exact whole stored function is related to its native body and specialized
by dependent congrFun at every original argument, checking its exact observed
pure-beta right endpoint with the outer let retained. Only the terminal Eq.rec
head in that body is abstracted to an internal variable of its original type;
outer-let normalization is proved while the head is neutral, then the exact
original recursor is immediately supplied. All arguments, binder types,
let values, other recursors and proof dictionaries remain unchanged.
The entire congrFun/Eq.trans bridge is sealed with its whole function and terminal recursor neutral; congrArg and Eq.mpr restore the original
public proposition. No external premise or replacement frame is introduced.
Every emitted proof remains subject to the unchanged strict Lean kernel. -/
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
open Lean Elab Meta Tactic

private def p053ProjectionBetaApps (value : Expr) (args : Array Expr) : Expr :=
  args.foldl (fun value arg =>
    match value.consumeMData with
    | .lam _ _ body _ => body.instantiate1 arg
    | _ => mkApp value arg) value

private def p053ProjectionStripLet (value : Expr) : Expr :=
  match value.consumeMData with
  | .letE _ _ item body _ => body.instantiate1 item
  | value => value

private def p053BuildActualCastTypedEvaluation (target : Expr) (castName genericName : Name) :
    MetaM Expr := do
  let target := target.consumeMData
  unless target.getAppFn.isConstOf ``HEq && target.getAppNumArgs == 4 do
    throwError "Expected the unchanged explicit heterogeneous value equality"
  let lhs := target.getAppArgs[1]!
  let some castCall := lhs.find? (fun sub => sub.isAppOf castName) |
    throwError "The original left endpoint does not contain the named stored cast"
  let .const _ levels := castCall.getAppFn |
    throwError "Expected the original stored cast constant"
  let .defnInfo stored ← getConstInfo castName |
    throwError "The named stored cast must be an existing definition"
  let body := stored.value.instantiateLevelParams stored.levelParams levels
  let raw := p053ProjectionStripLet (p053ProjectionBetaApps body castCall.getAppArgs)
  unless raw.getAppFn.isConstOf ``Eq.rec && raw.getAppNumArgs == 6 do
    throwError "The actual stored body is not the expected six-argument Eq.rec"
  let args := raw.getAppArgs
  let pointType := args[0]!
  let source := args[1]!
  let motive := args[2]!
  let originalJ := args[3]!
  let destination := args[4]!
  let originalEquality := args[5]!
  let isoFamily ← withLocalDeclD `q pointType fun q => do
    withLocalDeclD `hq (← mkEq source q) fun hq => do
      let instanceType := p053ProjectionBetaApps motive #[q, hq]
      if (instanceType.find? (fun sub => sub == hq)).isSome then
        throwError "The actual Eq.rec motive depends on its equality-proof binder"
      mkLambdaFVars #[q] instanceType
  unless lhs.getAppFn.isConstOf ``DFunLike.coe && lhs.getAppNumArgs == 6 do
    throwError "Expected the actual stored value as a fully applied DFunLike.coe"
  let evaluationArgs := lhs.getAppArgs
  unless evaluationArgs[4]! == castCall do
    throwError "The original stored cast is not the map in the value application"
  let originalVector := evaluationArgs[5]!
  let read ← withLocalDeclD `q pointType fun q => do
    withLocalDeclD `J (mkApp isoFamily q) fun J => do
      -- Infer the evaluation dictionaries from J : original isoFamily q.
      -- No original-destination dictionary expression is rewritten to q.
      let value ← mkAppM ``DFunLike.coe #[J, originalVector]
      mkLambdaFVars #[q, J] value
  let proof ← mkAppM genericName #[read, originalEquality, originalJ]
  return proof

private def p053ReplaceAppArgument (term : Expr) (index : Nat) (replacement : Expr) :
    MetaM Expr := do
  let args := term.getAppArgs
  unless index < args.size do throwError "Application argument index out of range"
  let mut result := term.getAppFn
  for i in [:args.size] do
    result := mkApp result (if i == index then replacement else args[i]!)
  return result

private def p053BuildActualCastFreeMapEquality (target : Expr) (castName genericName : Name) :
    MetaM Expr := do
  let target := target.consumeMData
  let direct ← p053BuildActualCastTypedEvaluation target castName genericName
  let directArgs := direct.getAppArgs
  unless directArgs.size == 8 do throwError "Expected the eight-argument generic transport proof"
  let targetArgs := target.getAppArgs
  let lhs := targetArgs[1]!.consumeMData
  let rhs := targetArgs[3]!.consumeMData
  unless lhs.getAppFn.isConstOf ``DFunLike.coe && lhs.getAppNumArgs == 6 &&
      rhs.getAppFn.isConstOf ``DFunLike.coe && rhs.getAppNumArgs == 6 do
    throwError "Expected the unchanged pair of fully applied map values"
  let la := lhs.getAppArgs
  let ra := rhs.getAppArgs
  unless la[5]! == ra[5]! do throwError "Expected the same original input vector at both endpoints"
  let castCall := la[4]!
  unless castCall.isAppOf castName do throwError "The original left map is not the stored cast"
  let .const _ levels := castCall.getAppFn | throwError "Expected the actual cast constant"
  let .defnInfo stored ← getConstInfo castName | throwError "Expected the actual stored definition"
  let raw := p053ProjectionStripLet (p053ProjectionBetaApps
    (stored.value.instantiateLevelParams stored.levelParams levels) castCall.getAppArgs)
  unless raw.getAppFn.isConstOf ``Eq.rec && raw.getAppNumArgs == 6 do
    throwError "Expected the actual six-argument Eq.rec"
  let originalJ := raw.getAppArgs[3]!
  let originalEquality := raw.getAppArgs[5]!
  unless originalJ == directArgs[7]! do throwError "Generic proof did not retain originalJ"
  unless originalEquality == directArgs[6]! do throwError "Generic proof did not retain original equality"
  let originalJType ← inferType originalJ
  let originalEqualityType ← inferType originalEquality
  let (annotatedType, freeProof) ← withLocalDeclD `h0 originalEqualityType fun h0 => do
    withLocalDeclD `J0 originalJType fun J0 => do
      let freeCast ← p053ReplaceAppArgument raw 3 J0
      let freeCast ← p053ReplaceAppArgument freeCast 5 h0
      let freeLeft ← p053ReplaceAppArgument lhs 4 freeCast
      let freeRight ← p053ReplaceAppArgument rhs 4 J0
      let freeTarget ← p053ReplaceAppArgument target 1 freeLeft
      let freeTarget ← p053ReplaceAppArgument freeTarget 3 freeRight
      let freeBody ← p053ReplaceAppArgument direct 7 J0
      let freeBody ← p053ReplaceAppArgument freeBody 6 h0
      let annotatedType ← mkForallFVars #[h0, J0] freeTarget
      let freeProof ← mkLambdaFVars #[h0, J0] freeBody
      return (annotatedType, freeProof)
  let applyAtOriginal ← withLocalDeclD `H annotatedType fun H => do
    mkLambdaFVars #[H] (mkApp2 H originalEquality originalJ)
  let result := mkApp applyAtOriginal freeProof
  return result

/- Only the terminal recursor head is abstracted. Builtin bounded fold walks
lambda/let/mdata wrappers and records their exact reconstruction closures.
Applying the accumulated closure rebuilds from the terminal node outward.
No owned recursion is introduced; exhausting 4096 steps returns none. -/
private def p053ReplaceTerminalRecursor (value expected replacement : Expr) : Option Expr :=
  let walkState : Expr × (Expr → Expr) × Bool :=
    (List.range 4096).foldl
      (fun (walkState : Expr × (Expr → Expr) × Bool) _ =>
        if walkState.2.2 then walkState else
        let previousRebuild := walkState.2.1
        match walkState.1 with
        | .lam n ty body bi =>
            (body, (fun tailExpr => previousRebuild (.lam n ty tailExpr bi)), false)
        | .letE n ty item body nondep =>
            (body, (fun tailExpr => previousRebuild (.letE n ty item tailExpr nondep)), false)
        | .mdata data body =>
            (body, (fun tailExpr => previousRebuild (.mdata data tailExpr)), false)
        | terminal => (terminal, previousRebuild, true))
      (value, (fun node => node), false)
  if !walkState.2.2 then none
  else if walkState.1.getAppFn == expected then
    some (walkState.2.1 (mkAppN replacement walkState.1.getAppArgs))
  else none

private def p053BuildActualCastNeutralBridgeParts (target : Expr)
    (castName genericName : Name) : MetaM (Array Expr) := do
  let target := target.consumeMData
  let rawCandidate ← p053BuildActualCastFreeMapEquality target castName genericName
  let lhs := target.getAppArgs[1]!.consumeMData
  unless lhs.getAppFn.isConstOf ``DFunLike.coe && lhs.getAppNumArgs == 6 do
    throwError "Expected the original public left map evaluation"
  let castCall := lhs.getAppArgs[4]!
  let .const name levels := castCall.getAppFn
    | throwError "Expected the original whole stored-function constant"
  unless name == castName do throwError "Stored-function head changed"
  let .defnInfo stored ← getConstInfo name
    | throwError "Expected the exact stored function definition"
  let wholeFunction := castCall.getAppFn
  let wholeBody := stored.value.instantiateLevelParams stored.levelParams levels
  let wholeFunctionType ← inferType wholeFunction
  let definingEqualityType ← mkEq wholeFunction wholeBody
  let definingRefl ← mkAppM ``Eq.refl #[wholeFunction]
  let typedEqualityBoundary ← withLocalDeclD `H definingEqualityType fun H =>
    mkLambdaFVars #[H] H
  let definingEquality := mkApp typedEqualityBoundary definingRefl
  let originalArguments := castCall.getAppArgs
  let rawMap := p053ProjectionStripLet (p053ProjectionBetaApps wholeBody originalArguments)
  unless rawMap.getAppFn.isConstOf ``Eq.rec && rawMap.getAppNumArgs == 6 do
    throwError "Applied original stored body changed its actual Eq.rec shape"
  let originalRecursor := rawMap.getAppFn
  let originalRecursorType ← inferType originalRecursor
  let (freeBridgeType, freeBridgeProof) ←
      withLocalDeclD `F wholeFunctionType fun F => do
    withLocalDeclD `R originalRecursorType fun R => do
      let some symbolicBody := p053ReplaceTerminalRecursor wholeBody originalRecursor R
        | throwError "Original native spine lacks the exact terminal Eq.rec"
      let some restoredBody := p053ReplaceTerminalRecursor symbolicBody R originalRecursor
        | throwError "Original terminal recursor could not be restored"
      unless restoredBody == wholeBody do
        throwError "Abstraction changed another part of the original native body"
      let symbolicRaw := p053ProjectionStripLet
        (p053ProjectionBetaApps symbolicBody originalArguments)
      unless symbolicRaw.getAppFn == R && symbolicRaw.getAppArgs == rawMap.getAppArgs do
        throwError "Neutral bridge changed an original recursor argument"
      let definingType ← mkEq F symbolicBody
      withLocalDeclD `H definingType fun H => do
        let mut specialized := H
        let mut expectedLeft := F
        let mut appliedArgs : Array Expr := #[]
        for arg in originalArguments do
          specialized ← mkAppM ``congrFun #[specialized, arg]
          expectedLeft := mkApp expectedLeft arg
          appliedArgs := appliedArgs.push arg
          let expectedRight := p053ProjectionBetaApps symbolicBody appliedArgs
          let specializedType ← instantiateMVars (← inferType specialized)
          unless specializedType.getAppFn.isConstOf ``Eq && specializedType.getAppNumArgs == 3 do
            throwError "Neutral original-argument specialization lost its equality type"
          let args := specializedType.getAppArgs
          unless args[1]! == expectedLeft && args[2]! == expectedRight do
            throwError "Neutral congrFun changed an exact original-argument endpoint"
          IO.println s!"P053_NEUTRAL_BRIDGE_CONGRFUN_RAW_ENDPOINT_PASS|step={appliedArgs.size}"
        unless expectedLeft == mkAppN F originalArguments do
          throwError "Original dependent argument list was not fully retained"
        let symbolicApplied := p053ProjectionBetaApps symbolicBody originalArguments
        let normalizationType ← mkEq symbolicApplied symbolicRaw
        let normalizationRefl ← mkAppM ``Eq.refl #[symbolicApplied]
        let normalizationBoundary ← withLocalDeclD `N normalizationType fun N =>
          mkLambdaFVars #[N] N
        let normalization := mkApp normalizationBoundary normalizationRefl
        let specializedType ← instantiateMVars (← inferType specialized)
        let observedNormalizationType ← instantiateMVars (← inferType normalization)
        unless observedNormalizationType.getAppFn.isConstOf ``Eq &&
            observedNormalizationType.getAppNumArgs == 3 do
          throwError "Neutral normalization lost its exact equality type"
        unless specializedType.getAppArgs[2]! == observedNormalizationType.getAppArgs[1]! do
          throwError "Neutral Eq.trans middle expressions differ"
        let composed ← mkAppM ``Eq.trans #[specialized, normalization]
        let composedType ← instantiateMVars (← inferType composed)
        unless composedType.getAppFn.isConstOf ``Eq && composedType.getAppNumArgs == 3 do
          throwError "Neutral composed map proof lost its exact equality type"
        unless composedType.getAppArgs[1]! == mkAppN F originalArguments &&
            composedType.getAppArgs[2]! == symbolicRaw do
          throwError "Neutral bridge changed an exact map endpoint"
        let familyType ← mkForallFVars #[F, R, H] composedType
        let familyProof ← mkLambdaFVars #[F, R, H] composed
        return (familyType, familyProof)
  let appliedBridge := mkApp3 freeBridgeProof wholeFunction originalRecursor definingEquality
  let appliedBridgeType ← instantiateMVars (← inferType appliedBridge)
  unless appliedBridgeType.getAppFn.isConstOf ``Eq && appliedBridgeType.getAppNumArgs == 3 do
    throwError "Fully supplied original bridge lost its equality type"
  unless appliedBridgeType.getAppArgs[1]! == castCall &&
      appliedBridgeType.getAppArgs[2]! == rawMap do
    throwError "Fully supplied original bridge changed an exact map endpoint"
  let appliedMapEqualityType ← mkEq castCall rawMap
  let typedMapBoundary ← withLocalDeclD `M appliedMapEqualityType fun M =>
    mkLambdaFVars #[M] M
  let mapEquality := mkApp typedMapBoundary appliedBridge
  let actualMapType ← inferType castCall
  let publicContext ← withLocalDeclD `K0 actualMapType fun K0 => do
    let newLeft ← p053ReplaceAppArgument lhs 4 K0
    let proposition ← p053ReplaceAppArgument target 1 newLeft
    mkLambdaFVars #[K0] proposition
  let propositionEquality ← mkAppM ``congrArg #[publicContext, mapEquality]
  let unfoldedTarget := mkApp publicContext rawMap
  let transport ← mkAppM ``Eq.mpr #[propositionEquality]
  let result := mkApp transport rawCandidate
  return #[definingEquality, freeBridgeType, freeBridgeProof, appliedBridge,
    mapEquality, propositionEquality, rawCandidate, unfoldedTarget, result]

syntax (name := p053NeutralBridgeCastValue) "p053_actual_cast_neutral_bridge " ident " using " ident : tactic

elab_rules : tactic
  | `(tactic| p053_actual_cast_neutral_bridge $castStx:ident using $genericStx:ident) =>
      withMainContext do
        let goal ← getMainGoal
        let target ← goal.getType
        let parts ← p053BuildActualCastNeutralBridgeParts target castStx.getId genericStx.getId
        let proof := parts[8]!
        Term.synthesizeSyntheticMVarsNoPostponing
        let proof ← instantiateMVars proof
        if proof.hasExprMVar || proof.hasLevelMVar then
          throwError "Actual value transport rejected an unresolved metavariable"
        if (proof.find? (fun sub => sub.isConstOf ``sorryAx)).isSome then
          throwError "Actual value transport rejected a direct or synthetic sorryAx"
        goal.assign proof
        replaceMainGoal []

namespace P053.ActualCastValueBridge
theorem dependent_cast_readback {A : Sort*} {D F : A → Sort*}
    (read : ∀ a, D a → F a) {a b : A} (h : a=b) (v : D a) :
    HEq (read b (h ▸ v)) (read a v) := by
  subst b
  rfl
#print axioms dependent_cast_readback
end P053.ActualCastValueBridge
