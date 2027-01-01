import FastBound

/-! Compose three scalar estimates using their exact operands. The terms are
checked by the kernel before the enclosing declaration is elaborated. -/
open Lean Meta Elab Term
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false

namespace Knot036.FastScale

theorem scale (x a u t : ℝ) (h : x ≤ a * u) (ha : 0 ≤ a) (hu : u ≤ t) :
    x ≤ a * t := h.trans (mul_le_mul_of_nonneg_left hu ha)

private def readTerm (s : Syntax) : TermElabM Expr := do
  let e ← Lean.Elab.Term.elabTerm s none
  Lean.Elab.Term.synthesizeSyntheticMVarsNoPostponing
  let e ← instantiateMVars e
  if e.hasMVar then throwError "unresolved input {e}"
  return e

private def sites (e : Expr) : TermElabM (Expr × Expr) := do
  let ctx ← instantiateLCtxMVars (← getLCtx)
  let v ← ofExceptKernelException <| Kernel.check (← getEnv) ctx e
  let tp := v.consumeMData.headBeta.consumeMData
  unless tp.isAppOf ``LE.le do throwError "expected a bound, got {tp}"
  return (tp.appFn!.appArg!,tp.appArg!)

elab "k036_scale " h:term " by_nonneg " a:term " to_bound " u:term : term => do
  let p ← readTerm h
  let q ← readTerm a
  let r ← readTerm u
  let (x,_) ← sites p
  let (_,c) ← sites q
  let (b,d) ← sites r
  let v := mkAppN (mkConst ``scale) #[x,c,b,d,p,q,r]
  let _ ← ofExceptKernelException <| Kernel.check (← getEnv) (← instantiateLCtxMVars (← getLCtx)) v
  return v

end Knot036.FastScale
