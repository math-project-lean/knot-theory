import P053KernelApplication

/-!
When converting two large dependent arguments, elaborating an application
in one step can expand the same channel repeatedly. The notation below
elaborates the function and the explicit arguments independently, just as
in p053_kernel_application. The result is the ordinary application of
these terms. The kernel checks it in the current local context.
-/
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false

open Lean Meta Elab Term

namespace Knot036.ExplicitApplication

private def completeArgument (s : Syntax) : TermElabM Expr := do
  let term ← Lean.Elab.Term.elabTerm s none
  Lean.Elab.Term.synthesizeSyntheticMVarsNoPostponing
  let term ← instantiateMVars term
  if term.hasMVar || term.hasSorry then
    throwError "expected a complete argument"
  return term

elab "k036_call " "(" hd:term ")" "[" args:term,* "]" : term => do
  if (← getOptions).getBool `debug.skipKernelTC false then
    throwError "kernel checking is required"
  let f ← completeArgument hd
  let values ← args.getElems.mapM fun arg => completeArgument arg
  let v := mkAppN f values
  let ctx ← instantiateLCtxMVars (← getLCtx)
  let _ ← ofExceptKernelException <| Kernel.check (← getEnv) ctx v
  return v

end Knot036.ExplicitApplication
