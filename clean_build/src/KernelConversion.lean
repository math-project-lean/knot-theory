import HSPair

/-! A closed, fully supplied term is first elaborated without the
expected type. Check its type and conversion with the original kernel,
so the elaborator need not unfold the entire chain of inherited norms.
No axioms or opaque substitutions are introduced. -/
open Lean Meta Elab Tactic
namespace Knot036.Tools
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false

elab "k036_exact " e:term : tactic => withMainContext do
  let value ← Lean.Elab.Tactic.elabTerm e none
  Lean.Elab.Term.synthesizeSyntheticMVarsNoPostponing
  let value ← instantiateMVars value
  let g ← getMainGoal
  let expected ← instantiateMVars (← g.getType)
  if value.hasMVar || expected.hasMVar then
    throwError "k036_exact expects fully instantiated terms"
  let env ← getEnv
  let lctx ← getLCtx
  let actual ← ofExceptKernelException <| Kernel.check env lctx value
  let ok ← ofExceptKernelException <| Kernel.isDefEq env lctx actual expected
  unless ok do
    throwError "kernel refused conversion from {actual} to {expected}"
  closeMainGoal (Name.mkSimple "k036_exact") value

end Knot036.Tools
