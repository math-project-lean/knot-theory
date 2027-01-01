import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.DG08CurrentActualComplexChains

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory
open scoped TensorProduct
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.CurrentCoefficients

variable {K L : ChainComplex (ModuleCat.{0} ℚ) ℕ}
variable {J M : ChainComplex (ModuleCat.{0} ℂ) ℕ}

abbrev QComplexCochain (K : ChainComplex (ModuleCat.{0} ℚ) ℕ) (n : ℕ) :=
  K.X n ⟶ restrictComplex.obj complexCoefficient

abbrev ComplexCochain (J : ChainComplex (ModuleCat.{0} ℂ) ℕ) (n : ℕ) :=
  J.X n ⟶ complexCoefficient

theorem fromRestriction_precompose {X Y : ModuleCat.{0} ℚ}
    (f : X ⟶ Y) (g : Y ⟶ restrictComplex.obj complexCoefficient) :
    fromRestriction (f ≫ g) = complexify.map f ≫ fromRestriction g := by
  apply complexify_hom_ext
  intro c z
  rfl

/-- Compare the SC20-style ℚ-linear complex-valued functional on the
literal rational chains with a ℂ-linear functional on the literal
complex chains. The chosen chain isomorphism is supplied by the tensor
comparison, not a cohomology hypothesis. -/
def tensorCochain (e : complexifyChain.obj K ≅ J) (n : ℕ) (a : QComplexCochain K n) :
    ComplexCochain J n :=
  e.inv.f n ≫ fromRestriction a

theorem tensorCochain_on_pure_tensor (e : complexifyChain.obj K ≅ J) (n : ℕ)
    (a : QComplexCochain K n) (c : ℂ) (v : K.X n) :
    tensorCochain e n a (e.hom.f n (c ⊗ₜ[ℚ] v)) =
      c • (show complexCoefficient from a v) := by
  have h := congrArg (fun F : complexifyChain.obj K ⟶ complexifyChain.obj K =>
    F.f n (c ⊗ₜ[ℚ] v)) e.hom_inv_id
  change e.inv.f n (e.hom.f n (c ⊗ₜ[ℚ] v)) = c ⊗ₜ[ℚ] v at h
  change fromRestriction a (e.inv.f n (e.hom.f n (c ⊗ₜ[ℚ] v))) = _
  rw [h,fromRestriction_tmul]

/-- Coboundary on the exact chain complexes, with the original incidence
signs. Works for the absolute and any subsequently qualified pair chain
isomorphism. -/
theorem tensorCochain_coboundary (e : complexifyChain.obj K ≅ J) (n : ℕ)
    (a : QComplexCochain K n) :
    tensorCochain e (n+1) (K.d (n+1) n ≫ a) = J.d (n+1) n ≫ tensorCochain e n a := by
  unfold tensorCochain
  rw [fromRestriction_precompose,←Category.assoc,←Category.assoc]
  congr 1
  exact e.inv.comm _ _

theorem tensorCochain_pullback (e : complexifyChain.obj K ≅ J)
    (e' : complexifyChain.obj L ≅ M) (f : K ⟶ L) (g : J ⟶ M)
    (h : g ≫ e'.inv = e.inv ≫ complexifyChain.map f) (n : ℕ) (a : QComplexCochain L n) :
    tensorCochain e n (f.f n ≫ a) = g.f n ≫ tensorCochain e' n a := by
  unfold tensorCochain
  rw [fromRestriction_precompose,←Category.assoc,←Category.assoc]
  congr 1
  exact (congrArg (fun F : J ⟶ complexifyChain.obj L => F.f n) h).symm

#print axioms tensorCochain_on_pure_tensor
#print axioms tensorCochain_coboundary
#print axioms tensorCochain_pullback
end KnotHolonomy.ContractRevision20261117.SourceForward0306.CurrentCoefficients
