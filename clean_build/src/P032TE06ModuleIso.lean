import Mathlib.Algebra.Category.ModuleCat.Basic

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
open CategoryTheory

namespace P032ModuleIso
theorem hom_inv {A B : ModuleCat.{0} ℤ} (i : A ≅ B) (a : B) :
    i.hom.hom (i.inv.hom a) = a := ConcreteCategory.congr_hom i.inv_hom_id a
theorem hom_injective {A B : ModuleCat.{0} ℤ} (i : A ≅ B) :
    Function.Injective i.hom.hom := i.toLinearEquiv.injective
theorem hom_surjective {A B : ModuleCat.{0} ℤ} (i : A ≅ B) :
    Function.Surjective i.hom.hom := i.toLinearEquiv.surjective
end P032ModuleIso
