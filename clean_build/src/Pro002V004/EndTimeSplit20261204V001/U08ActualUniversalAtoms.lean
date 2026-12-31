import KnotHolonomy.ProofExecution20261113.OriginalASDActualBodyAtomsGiveTheSameFinitePhysicalSquareAtlas
import Lean

/- Uncompiled EndTime split candidate; canonical source SHA cc0ddebea1a8eb09c2c57bbd113f91508bdb5865497fb62d546e33cb498ba9d4.
   Literal body lines 1369--1513; declarations and proofs below are unchanged. -/
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

/-!
The fixed body partition first constructs an actual small atom at each point
and only afterwards chooses a finite subcover of its particular body support.
Its local construction uses the indexed point solely through its underlying
ambient value. It never uses membership in that body support.

This module retains that exact local proof. Every occurrence of the underlying
point is abstracted to the same ambient variable, including occurrences in
internal dependent types. The indexed point binder is removed only after an
explicit syntactic unused-variable check. Every enclosing dependency is kept;
the declaration fails if any additional assumption survives extraction.

The resulting proof is submitted to the ordinary kernel with the original
universe parameters. No fixed parent, trust option, axiom, or type-checking
setting is changed. This supplies the actual finite-patch construction on the
reference end strip, where the global body residual itself has already vanished.
-/

namespace Pro002V004.OriginalEndActualUniversalAtoms

open Lean

private def replaceUnderlyingPoint (needle : Expr) :
    Nat → Expr → Nat → Except String Expr
  | 0, _, _ => .error "Literal-point abstraction exceeded its finite structural budget"
  | fuel+1, e, depth => do
    if !e.hasLooseBVar (depth+1) then
      return e
    else if e == needle.liftLooseBVars 0 depth then
      return .bvar depth
    else
      match e with
      | .app f a => return (.app (← replaceUnderlyingPoint needle fuel f depth)
          (← replaceUnderlyingPoint needle fuel a depth))
      | .lam n t b bi => return (.lam n (← replaceUnderlyingPoint needle fuel t depth)
          (← replaceUnderlyingPoint needle fuel b (depth+1)) bi)
      | .forallE n t b bi => return (.forallE n (← replaceUnderlyingPoint needle fuel t depth)
          (← replaceUnderlyingPoint needle fuel b (depth+1)) bi)
      | .letE n t v b nondep => return (.letE n
          (← replaceUnderlyingPoint needle fuel t depth)
          (← replaceUnderlyingPoint needle fuel v depth)
          (← replaceUnderlyingPoint needle fuel b (depth+1)) nondep)
      | .mdata d b => return .mdata d (← replaceUnderlyingPoint needle fuel b depth)
      | .proj n i b => return .proj n i (← replaceUnderlyingPoint needle fuel b depth)
      | _ => return e

private def retainLambda (n : Name) (t b : Expr) (bi : BinderInfo) : Expr :=
  if b.hasLooseBVar 0 then .lam n t b bi else b.lowerLooseBVars 1 1

private def retainLet (n : Name) (t v b : Expr) (nondep : Bool) : Expr :=
  if b.hasLooseBVar 0 then .letE n t v b nondep else b.lowerLooseBVars 1 1

private def extractActualLocalConstruction : Nat → Expr → Except String (Option Expr)
  | 0, _ => .error "Actual atom extraction exceeded its finite structural budget"
  | fuel+1, e => do
    match e with
    | .letE n _ v _ _ =>
      if n == `hAll then
        let .lam _ _ indexedBody _ := v
          | throw "The fixed hAll proof is not the original indexed-point lambda"
        let .letE pointName pointType pointValue pointBody _ := indexedBody
          | throw "The fixed indexed point no longer has its explicit ambient-value let"
        unless pointName == `z do
          throw "The fixed ambient-point name changed"
        unless pointValue.getAppFn.isConstOf ``Subtype.val do
          throw "The fixed point is not the original subtype value"
        let down := pointValue.getAppArgs.back!
        unless down.getAppFn.isConstOf ``ULift.down && down.getAppArgs.back! == .bvar 0 do
          throw "The fixed point does not read its own original lifted index"
        if pointType.hasLooseBVar 0 then
          throw "The ambient-point type depends on compact-body membership"
        let abstracted ← replaceUnderlyingPoint (pointValue.liftLooseBVars 0 1) 4096 pointBody 0
        if abstracted.hasLooseBVar 1 then
          throw "The original indexed point or compact-body membership remains in the proof"
        return some <| .lam pointName (pointType.lowerLooseBVars 1 1)
          (abstracted.lowerLooseBVars 2 1) .default
      else
        match e with
        | .letE name ty val body nondep =>
          if let some found ← extractActualLocalConstruction fuel body then
            return some (retainLet name ty val found nondep)
          else
            extractActualLocalConstruction fuel val
        | _ => throw "Unreachable local-construction let shape"
    | .lam n t b bi =>
      return (← extractActualLocalConstruction fuel b).map (fun found => retainLambda n t found bi)
    | .app f a =>
      if let some found ← extractActualLocalConstruction fuel f then
        return some found
      else
        extractActualLocalConstruction fuel a
    | .mdata _ b => extractActualLocalConstruction fuel b
    | .proj _ _ b => extractActualLocalConstruction fuel b
    | _ => return none

open Lean Elab Command Meta in
run_cmd liftTermElabM do
  if debug.skipKernelTC.get (← getOptions) then
    throwError "The actual universal atom proof requires ordinary kernel checking"
  let parent :=
    `KnotHolonomy.ProofExecution20261113.OriginalASDActualBodyAtomsGiveTheSameFinitePhysicalSquareAtlas.the_actual_body_residual_has_its_same_finite_regular_and_axis_cover
  let destination :=
    `Pro002V004.OriginalEndActualUniversalAtoms.every_original_ambient_point_has_its_same_actual_small_axis_or_regular_atom
  let .thmInfo original ← getConstInfo parent
    | throwError "The fixed atom supplier must be a theorem with its original proof"
  let value ← match extractActualLocalConstruction 4096 original.value with
    | .ok (some v) => pure v
    | .ok none => throwError "The fixed original hAll construction was not found"
    | .error message => throwError "Actual atom extraction: {message}"
  if value.hasLooseBVars || value.hasFVar || value.hasMVar then
    throwError "The extracted actual atom proof is not a closed proof expression"
  let type ← inferType value
  let expected : Array Name :=
    #[`K, `disk, `ν, `omega, `S, `hS, `hWeight, `hWeightLift,
      `ε, `hε, `hε', `W, `Ureg, `hOn, `z]
  forallTelescopeReducing type fun args _ => do
    let names ← args.mapM fun x => return (← x.fvarId!.getDecl).userName
    unless names == expected do
      throwError "The extracted proof retained unexpected assumptions: {names}"
  logInfo m!"V004_UNIVERSAL_ACTUAL_ATOM_PARENT {parent}"
  logInfo "V004_UNIVERSAL_ACTUAL_ATOM_BODY_MEMBERSHIP_UNUSED_AFTER_LITERAL_POINT_ABSTRACTION"
  withOptions (fun o => ((o.setBool `pp.universes true).set `pp.maxDepth (10000 : Nat)).set `pp.maxSteps (2000000 : Nat)) do
    logInfo m!"V004_UNIVERSAL_ACTUAL_ATOM_TYPE_BEGIN\n{← ppExpr type}\nV004_UNIVERSAL_ACTUAL_ATOM_TYPE_END"
  addDecl <| .thmDecl {
    name := destination
    levelParams := original.levelParams
    type := type
    value := value }
  let .thmInfo checked ← getConstInfo destination
    | throwError "The extracted actual atom result was not installed as a theorem"
  unless checked.type == type && checked.value == value &&
      checked.levelParams == original.levelParams do
    throwError "The kernel declaration differs from the extracted actual proof"
  logInfo "V004_UNIVERSAL_ACTUAL_ATOM_KERNEL_DECLARATION_ADDED_WITH_EXACT_PROOF"

#print axioms every_original_ambient_point_has_its_same_actual_small_axis_or_regular_atom

end Pro002V004.OriginalEndActualUniversalAtoms

