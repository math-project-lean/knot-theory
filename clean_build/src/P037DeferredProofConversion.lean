import Lean.Elab.Tactic.ElabTerm
import Lean.Elab.ElabRules
import Lean.Util.FindExpr

/-! A narrowly scoped elaboration aid. It infers the supplied proof term
without an expected type, rejects every unresolved expression/universe
metavariable, and assigns that term to the original goal. The final Lean
kernel must still check the original explicit declaration type against the
assigned body. Use only with --trust=0 and debug.skipKernelTC=false; this
module does not alter either setting or add a logical axiom. -/
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
open Lean Elab Meta Tactic

private def p037HasDirectSorry (proof : Expr) : Bool :=
  (proof.find? (fun sub => sub.isConstOf ``sorryAx)).isSome


syntax (name := p037ExactDeferred) "p037_exact_deferred " term : tactic

elab_rules : tactic
  | `(tactic| p037_exact_deferred $stx:term) => withMainContext do
      let proof ← Term.elabTerm stx none
      Term.synthesizeSyntheticMVarsNoPostponing
      let proof ← instantiateMVars proof
      if proof.hasExprMVar || proof.hasLevelMVar then
        throwError "P037 deferred conversion rejected an unresolved metavariable"
      if p037HasDirectSorry proof then
        throwError "P037 deferred conversion rejected a direct or synthetic sorryAx"
      let goal ← getMainGoal
      goal.assign proof
      replaceMainGoal []
