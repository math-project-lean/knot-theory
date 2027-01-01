import TauCeti.AlgebraicTopology.Cohomology.Kronecker
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! Rational relative cohomology is the actual dual of the actual relative
singular chain homology. Injectivity is proved by a linear retraction; it is
not an additional geometric or numerical input. No Thom class or original
cube normalization is asserted by this module. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open CategoryTheory CategoryTheory.Limits
namespace KnotHolonomy.ContractRevision20261109.SourceRationalRelativeKronecker
universe u

def rationalModuleInjective (M : ModuleCat.{u} ℚ) : Injective M where
  factors := by
    intro X Y g f hf
    obtain ⟨r, hr⟩ := LinearMap.exists_leftInverse_of_injective f.hom
      (LinearMap.ker_eq_bot.mpr ((ModuleCat.mono_iff_injective f).mp hf))
    refine ⟨ModuleCat.ofHom (g.hom ∘ₗ r), ?_⟩
    ext x
    change g (r (f x)) = g x
    exact congrArg g (LinearMap.congr_fun hr x)

def rationalRelativeKroneckerEquiv (P : TopPair.{u}) (R M : ModuleCat.{u} ℚ)
    (n : ℕ) :
    P.singularCohomology R ℚ M n ≃ₗ[ℚ] (P.singularHomology R n ⟶ M) := by
  letI := rationalModuleInjective M
  exact TauCeti.ChainComplex.kroneckerEquiv ℚ (P.singularChainComplex R) M n

@[simp] theorem rationalRelativeKroneckerEquiv_apply
    (P : TopPair.{u}) (R M : ModuleCat.{u} ℚ) (n : ℕ)
    (a : P.singularCohomology R ℚ M n) :
    rationalRelativeKroneckerEquiv P R M n a =
      P.singularKronecker (R := R) (M := M) ℚ n a := by
  letI := rationalModuleInjective M
  exact TauCeti.ChainComplex.kroneckerEquiv_apply n a

def rationalRelativeClass (P : TopPair.{u}) (R M : ModuleCat.{u} ℚ) (n : ℕ)
    (l : P.singularHomology R n ⟶ M) : P.singularCohomology R ℚ M n :=
  (rationalRelativeKroneckerEquiv P R M n).symm l

@[simp] theorem rationalRelativeClass_evaluation
    (P : TopPair.{u}) (R M : ModuleCat.{u} ℚ) (n : ℕ)
    (l : P.singularHomology R n ⟶ M) :
    P.singularKronecker (R := R) (M := M) ℚ n (rationalRelativeClass P R M n l) = l :=
  (rationalRelativeKroneckerEquiv P R M n).apply_symm_apply l

theorem rationalRelativeClass_unique
    (P : TopPair.{u}) (R M : ModuleCat.{u} ℚ) (n : ℕ)
    (l : P.singularHomology R n ⟶ M) (a : P.singularCohomology R ℚ M n)
    (ha : P.singularKronecker (R := R) (M := M) ℚ n a = l) :
    a = rationalRelativeClass P R M n l := by
  apply (rationalRelativeKroneckerEquiv P R M n).injective
  simpa only [rationalRelativeKroneckerEquiv_apply, rationalRelativeClass_evaluation] using ha

theorem rationalRelativeClass_naturality
    {P Q : TopPair.{u}} (f : P ⟶ Q) (R M : ModuleCat.{u} ℚ) (n : ℕ)
    (l : Q.singularHomology R n ⟶ M) :
    TopPair.singularCohomologyMap f n (rationalRelativeClass Q R M n l) =
      rationalRelativeClass P R M n (P.singularHomologyMap f R n ≫ l) := by
  apply rationalRelativeClass_unique
  rw [TopPair.singularKronecker_naturality, rationalRelativeClass_evaluation]

theorem rationalRelativeCohomology_eq_zero_of_isZero
    (P : TopPair.{u}) (R M : ModuleCat.{u} ℚ) (n : ℕ)
    (h : IsZero (P.singularHomology R n)) (a : P.singularCohomology R ℚ M n) :
    a = 0 := by
  apply (rationalRelativeKroneckerEquiv P R M n).injective
  exact h.eq_of_src _ _

#print axioms rationalModuleInjective
#print axioms rationalRelativeKroneckerEquiv
#print axioms rationalRelativeClass_naturality
end KnotHolonomy.ContractRevision20261109.SourceRationalRelativeKronecker
end
