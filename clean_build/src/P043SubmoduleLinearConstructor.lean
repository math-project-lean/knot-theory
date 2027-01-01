import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Module.Submodule.Defs


set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option maxHeartbeats 200000
set_option maxRecDepth 8192

/-! Ordinary construction between the same two submodules.  The additive
inputs use their direct submodule additions.  The input scalar action is
the original action projected from Submodule.module, and the output scalar
action is the ordinary direct Submodule action.  Their compatibility with
the LinearMap field types is checked here on generic ambient carriers. -/
namespace P043SubmoduleLinearConstructor

universe uR uE uF

variable {R : Type uR} {E : Type uE} {F : Type uF}
  [Semiring R] [AddCommMonoid E] [AddCommMonoid F]
  [Module R E] [Module R F]
  (P : Submodule R E) (Q : Submodule R F)
  (f : P → Q)
  (hAdd : ∀ a b : P, f (a + b) = f a + f b)
  (hSmul : ∀ (c : R) (a : P),
    f (@HSMul.hSMul R P P
      (@instHSMul R P ((Submodule.module P).toSMul)) c a) = c • f a)

def make : P →ₗ[R] Q where
  toFun := f
  map_add' := hAdd
  map_smul' := hSmul

theorem toFun : (make P Q f hAdd hSmul : P → Q) = f := rfl

theorem mapAddInput : (make P Q f hAdd hSmul).map_add' = hAdd := rfl

theorem mapSmulInput : (make P Q f hAdd hSmul).map_smul' = hSmul := rfl

#print axioms make
#print axioms toFun
#print axioms mapAddInput
#print axioms mapSmulInput

end P043SubmoduleLinearConstructor
