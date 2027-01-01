import KernelConversion

/-! Supply big inherited concrete terms without putting reducibility
hints on any global instance. Head and arguments are elaborated separately.
The built proof and conversion are both checked by Lean's kernel. -/
open Lean Meta Elab Tactic
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
namespace Knot036.KernelSlots

theorem pos {X Y : Type*} [AddCommGroup X] [Module ℝ X]
    [NormedAddCommGroup Y] [Module ℝ Y] (L : X →ₗ[ℝ] Y)
    (u x y : X) (a b : ℝ) (he : u = x+y)
    (hx : ‖L x‖ ≤ a) (hy : ‖L y‖ ≤ b) :
    ‖L u‖ ≤ a + b := by
  rw [he,map_add]
  exact (norm_add_le _ _).trans (add_le_add hx hy)

theorem neg {X Y : Type*} [AddCommGroup X] [Module ℝ X]
    [NormedAddCommGroup Y] [Module ℝ Y] (L : X →ₗ[ℝ] Y)
    (u x y : X) (a b : ℝ) (he : u = -x+y)
    (hx : ‖L x‖ ≤ a) (hy : ‖L y‖ ≤ b) :
    ‖L u‖ ≤ a + b := by
  rw [he,map_add,map_neg]
  apply (norm_add_le _ _).trans
  rw [norm_neg]
  exact add_le_add hx hy

theorem triple {X Y : Type*} [AddCommGroup X] [Module ℝ X]
    [NormedAddCommGroup Y] [Module ℝ Y] (L : X →ₗ[ℝ] Y)
    (u x y z : X) (a b c : ℝ) (he : u = x-y-z)
    (hx : ‖L x‖ ≤ a) (hy : ‖L y‖ ≤ b) (hz : ‖L z‖ ≤ c) :
    ‖L u‖ ≤ a + b + c := by
  rw [he,map_sub,map_sub]
  exact (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add hx hy)) hz)

private def readAll (s : Syntax) : TacticM Expr := do
  let e ← Lean.Elab.Tactic.elabTerm s none
  Lean.Elab.Term.synthesizeSyntheticMVarsNoPostponing
  let e ← instantiateMVars e
  if e.hasMVar then throwError "term has unsolved metavariables: {e}"
  return e

private def kernelType (e : Expr) : TacticM Expr := do
  ofExceptKernelException <| Kernel.check (← getEnv) (← getLCtx) e

private def finish (v : Expr) : TacticM Unit := do
  let actual ← kernelType v
  let expected ← instantiateMVars (← (← getMainGoal).getType)
  if expected.hasMVar then throwError "expected type has unsolved metavariables"
  let ok ← ofExceptKernelException <| Kernel.isDefEq (← getEnv) (← getLCtx) actual expected
  unless ok do throwError "kernel does not identify {actual} with goal {expected}"
  closeMainGoal (Name.mkSimple "k036_slots") v

elab "k036_slots " hd:term " using " h:term " and " t:term " and " r:term : tactic =>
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
  let x := (← kernelType a).appArg!
  let y := (← kernelType b).appArg!
  finish (mkAppN f #[u,l,right,x,y,e,a,b])

elab "k036_feed " hd:term " from_slots " "[" args:term,* "]" : tactic =>
    withMainContext do
  let f ← readAll hd
  let vals ← args.getElems.mapM fun s => readAll s
  finish (mkAppN f vals)

end Knot036.KernelSlots
