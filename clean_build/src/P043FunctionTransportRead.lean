import Mathlib.Logic.Function.Basic

/-! A reading through an actual transported function. No algebraic or geometric instances are inferred in its conclusion. -/
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 200000

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043FunctionTransportRead
universe uA uB uC uV
variable {A : Sort uA} {B : Sort uB} {C : Sort uC} {V : Sort uV}

theorem read_comp (q : A → C) (e : B → C) (inv : C → B)
    (f f0 : A → B) (hq : ∀a,q a=e (f a)) (hf : ∀a,f a=f0 a)
    (hcancel : ∀b,inv (e b)=b) (read : B → V) (value : A → V)
    (hread : ∀a,read (f0 a)=value a) (a : A) :
    read (inv (q a))=value a := by
  have hc : inv (q a)=f0 a :=
    (congrArg inv (hq a)).trans ((hcancel (f a)).trans (hf a))
  exact (congrArg read hc).trans (hread a)

#print axioms read_comp
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043FunctionTransportRead
