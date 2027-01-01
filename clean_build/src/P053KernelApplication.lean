import Lean.Elab.Tactic.Basic
import Lean.Elab.Tactic.BuiltinTactic
import Lean.Elab.Tactic.ElabTerm
import Lean.Elab.SyntheticMVars

/-! Construct an ordinary application from fully elaborated existing
expressions. The unchanged declaration kernel checks the complete term
against the original goal. This avoids repeating the same conversion in
the tactic elaborator; it adds no proof constant or axiom to that term. -/
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
open Lean Meta Elab Tactic

private def p053CheckConcrete (label : String) (e : Expr) : TacticM Unit := do
  if e.hasExprMVar || e.hasLevelMVar then
    throwError "Unresolved expression or universe metavariable in {label}"
  if e.hasSorry then
    throwError "Direct or synthetic sorryAx in {label}"

syntax (name := p053KernelApplication) "p053_kernel_application " "(" term ")"
    "[" term,* "]" : tactic

elab_rules : tactic
  | `(tactic| p053_kernel_application ($fn:term) [$arguments:term,*]) =>
    withMainContext do
      if (← getOptions).getBool `debug.skipKernelTC false then
        throwError "The original declaration kernel check must be enabled"
      let head ← Term.elabTerm fn none
      let args ← arguments.getElems.mapM fun argument => Term.elabTerm argument none
      Term.synthesizeSyntheticMVarsNoPostponing
      let head ← instantiateMVars head
      let args ← args.mapM instantiateMVars
      let proof := mkAppN head args
      p053CheckConcrete "application body" proof
      let goal ← getMainGoal
      p053CheckConcrete "original goal type" (← instantiateMVars (← goal.getType))
      for localDecl in (← getLCtx) do
        p053CheckConcrete "local binder type" (← instantiateMVars localDecl.type)
        if let some value := localDecl.value? then
          p053CheckConcrete "local binder body" (← instantiateMVars value)
      goal.assign proof
      replaceMainGoal []

namespace P053.KernelApplication
theorem ordinary_identity (n : Nat) : n = n := by
  p053_kernel_application (Eq.refl (α := Nat)) [n]

#print axioms ordinary_identity
end P053.KernelApplication
