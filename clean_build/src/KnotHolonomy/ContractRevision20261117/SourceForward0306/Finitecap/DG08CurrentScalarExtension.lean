import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.LinearAlgebra.Complex.Module
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.CategoryTheory.Adjunction.Basic

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory
open scoped TensorProduct
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.CurrentCoefficients

/-- The actual complex tensor extension on rational modules. This new
component uses the mathematical tensor universal property directly. -/
def complexify : ModuleCat.{0} ℚ ⥤ ModuleCat.{0} ℂ where
  obj X := ModuleCat.of ℂ (ℂ ⊗[ℚ] X)
  map f := ModuleCat.ofHom
    (TensorProduct.AlgebraTensorModule.map (LinearMap.id : ℂ →ₗ[ℂ] ℂ) f.hom)
  map_id X := by
    apply ModuleCat.hom_ext
    apply TensorProduct.AlgebraTensorModule.ext
    intro c x
    rfl
  map_comp f g := by
    apply ModuleCat.hom_ext
    apply TensorProduct.AlgebraTensorModule.ext
    intro c x
    rfl

@[simp] theorem complexify_map_tmul {X Y : ModuleCat.{0} ℚ} (f : X ⟶ Y) (c : ℂ) (x : X) :
    complexify.map f (c ⊗ₜ[ℚ] x) = c ⊗ₜ[ℚ] f x := rfl

theorem complexify_hom_ext {X : ModuleCat.{0} ℚ} {Y : ModuleCat.{0} ℂ}
    {f g : complexify.obj X ⟶ Y}
    (h : ∀ (c : ℂ) (x : X), f (c ⊗ₜ[ℚ] x) = g (c ⊗ₜ[ℚ] x)) : f = g := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro v
  change f v = g v
  induction v using TensorProduct.induction_on with
  | zero => simp
  | tmul c x => exact h c x
  | add a b ha hb => simp only [map_add,ha,hb]

def restrictComplex : ModuleCat.{0} ℂ ⥤ ModuleCat.{0} ℚ where
  obj X :=
    letI : Module ℚ X := Module.restrictScalars ℚ ℂ X
    ModuleCat.of ℚ X
  map {X Y} f := by
    letI : Module ℚ X := Module.restrictScalars ℚ ℂ X
    letI : Module ℚ Y := Module.restrictScalars ℚ ℂ Y
    letI : IsScalarTower ℚ ℂ X := IsScalarTower.restrictScalars ℚ ℂ X
    letI : IsScalarTower ℚ ℂ Y := IsScalarTower.restrictScalars ℚ ℂ Y
    exact ModuleCat.ofHom (f.hom.restrictScalars ℚ)
  map_id X := rfl
  map_comp f g := rfl

def intoRestriction {X : ModuleCat.{0} ℚ} {Y : ModuleCat.{0} ℂ}
    (f : complexify.obj X ⟶ Y) : X ⟶ restrictComplex.obj Y := by
  letI : Module ℚ Y := Module.restrictScalars ℚ ℂ Y
  letI : IsScalarTower ℚ ℂ Y := IsScalarTower.restrictScalars ℚ ℂ Y
  exact ModuleCat.ofHom (TensorProduct.AlgebraTensorModule.curry f.hom 1)

@[simp] theorem intoRestriction_apply {X : ModuleCat.{0} ℚ} {Y : ModuleCat.{0} ℂ}
    (f : complexify.obj X ⟶ Y) (x : X) :
    intoRestriction f x = f ((1:ℂ) ⊗ₜ[ℚ] x) := rfl

def fromRestriction {X : ModuleCat.{0} ℚ} {Y : ModuleCat.{0} ℂ}
    (g : X ⟶ restrictComplex.obj Y) : complexify.obj X ⟶ Y := by
  letI : Module ℚ Y := Module.restrictScalars ℚ ℂ Y
  letI : IsScalarTower ℚ ℂ Y := IsScalarTower.restrictScalars ℚ ℂ Y
  exact ModuleCat.ofHom (LinearMap.liftBaseChange ℂ g.hom)

@[simp] theorem fromRestriction_tmul {X : ModuleCat.{0} ℚ} {Y : ModuleCat.{0} ℂ}
    (g : X ⟶ restrictComplex.obj Y) (c : ℂ) (x : X) :
    fromRestriction g (c ⊗ₜ[ℚ] x) = c • (show Y from g x) := rfl

def complexifyHomEquiv (X : ModuleCat.{0} ℚ) (Y : ModuleCat.{0} ℂ) :
    (complexify.obj X ⟶ Y) ≃ (X ⟶ restrictComplex.obj Y) where
  toFun := intoRestriction
  invFun := fromRestriction
  left_inv f := by
    apply complexify_hom_ext
    intro c x
    change fromRestriction (intoRestriction f) (c ⊗ₜ[ℚ] x) = f (c ⊗ₜ[ℚ] x)
    rw [fromRestriction_tmul,intoRestriction_apply]
    have he : c • ((1:ℂ) ⊗ₜ[ℚ] x) = c ⊗ₜ[ℚ] x := by
      change (c*1) ⊗ₜ[ℚ] x = c ⊗ₜ[ℚ] x
      rw [mul_one]
    exact (f.hom.map_smul c ((1:ℂ) ⊗ₜ[ℚ] x)).symm.trans (congrArg f he)
  right_inv g := by
    apply ModuleCat.hom_ext
    ext x
    change intoRestriction (fromRestriction g) x = g x
    rw [intoRestriction_apply,fromRestriction_tmul,one_smul]

/-- Restriction/extension adjunction, checked from pure tensors. -/
def complexifyAdjunction : complexify ⊣ restrictComplex :=
  Adjunction.mkOfHomEquiv
    { homEquiv := complexifyHomEquiv
      homEquiv_naturality_left_symm := by
        intro X' X Y f g
        apply complexify_hom_ext
        intro c x
        rfl
      homEquiv_naturality_right := by
        intro X Y Y' f g
        apply ModuleCat.hom_ext
        ext x
        rfl }

instance : complexify.IsLeftAdjoint := complexifyAdjunction.isLeftAdjoint

instance : complexify.Additive where
  map_add := by
    intro X Y f g
    apply complexify_hom_ext
    intro c x
    change c ⊗ₜ[ℚ] (f x + g x) = c ⊗ₜ[ℚ] f x + c ⊗ₜ[ℚ] g x
    exact TensorProduct.tmul_add _ _ _

#print axioms complexifyAdjunction
end KnotHolonomy.ContractRevision20261117.SourceForward0306.CurrentCoefficients
