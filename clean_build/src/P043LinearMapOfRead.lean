import Mathlib.Algebra.Module.LinearMap.Defs

/-! A function is linear when its separating linear reading equals a
pointwise linear raw reading. No geometry is assumed in this helper. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 200000

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043LinearMapOfRead
universe uK uA uB uP uV
variable {𝕜 : Type uK} [Semiring 𝕜]
  {A : Type uA} [AddCommMonoid A] [Module 𝕜 A]
  {B : Type uB} [AddCommMonoid B] [Module 𝕜 B]
  {P : Type uP}
  {V : Type uV} [AddCommMonoid V] [Module 𝕜 V]
  (read : B → P → V)
  (separates : ∀b c,(∀p,read b p=read c p)→b=c)
  (read_add : ∀b c p,read (b+c) p=read b p+read c p)
  (read_smul : ∀(a : 𝕜) (b : B) (p : P),read (a•b) p=a•read b p)
  (f : A → B) (raw : A → P → V)
  (read_f : ∀a p,read (f a) p=raw a p)
  (raw_add : ∀a b p,raw (a+b) p=raw a p+raw b p)
  (raw_smul : ∀(c : 𝕜) (a : A) (p : P),raw (c•a) p=c•raw a p)

def linear : A →ₗ[𝕜] B where
  toFun := f
  map_add' a b := separates _ _ (fun p =>
    (read_f (a+b) p).trans ((raw_add a b p).trans
      ((congrArg₂ (fun u v : V=>u+v) (read_f a p) (read_f b p)).symm.trans
        (read_add (f a) (f b) p).symm)))
  map_smul' c a := by
    change f (c•a)=c•f a
    exact separates _ _ (fun p =>
      (read_f (c•a) p).trans ((raw_smul c a p).trans
        ((congrArg (fun v : V=>c•v) (read_f a p)).symm.trans
          (read_smul c (f a) p).symm)))

theorem linear_apply (a : A) :
    linear read separates read_add read_smul f raw read_f raw_add raw_smul a=f a := rfl

#print axioms linear
#print axioms linear_apply
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043LinearMapOfRead
