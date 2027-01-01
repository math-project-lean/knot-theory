import KernelSlots
open Lean Meta Elab Tactic
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
namespace Knot036.FastBound

private def readAll (s : Syntax) : TacticM Expr := do
  let e ← Lean.Elab.Tactic.elabTerm s none
  Lean.Elab.Term.synthesizeSyntheticMVarsNoPostponing
  let e ← instantiateMVars e
  if e.hasMVar then throwError "term has unsolved metavariables: {e}"
  return e

private def kernelType (e : Expr) : TacticM Expr := do
  ofExceptKernelException <| Kernel.check (← getEnv) (← instantiateLCtxMVars (← getLCtx)) e

private def finish (v : Expr) : TacticM Unit := do
  let actual ← kernelType v
  let expected ← instantiateMVars (← (← getMainGoal).getType)
  if expected.hasMVar then throwError "expected type has unsolved metavariables"
  let ok ← ofExceptKernelException <| Kernel.isDefEq (← getEnv) (← instantiateLCtxMVars (← getLCtx)) actual expected
  unless ok do throwError "kernel does not identify {actual} with goal {expected}"
  closeMainGoal (Name.mkSimple "k036_sum") v

private def bound (e : Expr) : TacticM Expr := do
  let t := (← kernelType e).consumeMData.headBeta.consumeMData
  unless t.isAppOf ``LE.le do throwError "expected an inequality, got {t}"
  return t.appArg!

elab "k036_done " hd:term : tactic => withMainContext do
  finish (← readAll hd)

elab "k036_sum " hd:term " using " h:term " and " t:term " and " r:term : tactic =>
    withMainContext do
  let f ← readAll hd
  let e ← readAll h
  let a ← readAll t
  let b ← readAll r
  let tp := (← kernelType e).consumeMData
  unless tp.isAppOfArity ``Eq 3 do throwError "expected an equality"
  let u := tp.appFn!.appArg!
  let rhs := tp.appArg!.consumeMData
  unless rhs.isAppOf ``HAdd.hAdd do throwError "expected sum, got {rhs}"
  let first := rhs.appFn!.appArg!.consumeMData
  let l := if first.isAppOf ``Neg.neg then first.appArg! else first
  let right := rhs.appArg!
  let x ← bound a
  let y ← bound b
  finish (mkAppN f #[u,l,right,x,y,e,a,b])

elab "k036_sub " hd:term " using " h:term " and " t:term " and " r:term " and " k:term : tactic =>
    withMainContext do
  let f ← readAll hd
  let e ← readAll h
  let a ← readAll t
  let b ← readAll r
  let c ← readAll k
  let tp := (← kernelType e).consumeMData
  unless tp.isAppOfArity ``Eq 3 do throwError "expected an equality"
  let u := tp.appFn!.appArg!
  let rhs := tp.appArg!.consumeMData
  unless rhs.isAppOf ``HSub.hSub do throwError "expected difference, got {rhs}"
  let first := rhs.appFn!.appArg!.consumeMData
  unless first.isAppOf ``HSub.hSub do throwError "expected difference, got {first}"
  let x ← bound a
  let y ← bound b
  let z ← bound c
  finish (mkAppN f #[u,first.appFn!.appArg!,first.appArg!,rhs.appArg!,x,y,z,e,a,b,c])

elab "k036_bind " hd:term " from_slots " "[" args:term,* "]" : tactic =>
    withMainContext do
  let f ← readAll hd
  let vals ← args.getElems.mapM fun s => readAll s
  finish (mkAppN f vals)

end Knot036.FastBound
