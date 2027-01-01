import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.DG08KroneckerActualTensorComparison

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.CurrentCoefficients

variable {K : ChainComplex (ModuleCat.{0} ℚ) ℕ} {J : ChainComplex (ModuleCat.{0} ℂ) ℕ}

/-- The literal complex-valued rational cochain carrier and the literal
complex-linear cochain carrier are equivalent, not merely mapped.
The inverse evaluates on the normalized tensor unit. -/
def tensorCochainEquiv (e : complexifyChain.obj K ≅ J) (n : ℕ) :
    QComplexCochain K n ≃ ComplexCochain J n where
  toFun := tensorCochain e n
  invFun b := intoRestriction (e.hom.f n ≫ b)
  left_inv a := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    change tensorCochain e n a (e.hom.f n ((1:ℂ) ⊗ₜ[ℚ] z)) = a z
    exact (tensorCochain_on_pure_tensor e n a (1:ℂ) z).trans (one_smul _ _)
  right_inv b := by
    change e.inv.f n ≫ fromRestriction (intoRestriction (e.hom.f n ≫ b)) = b
    have h := (complexifyHomEquiv (K.X n) complexCoefficient).left_inv (e.hom.f n ≫ b)
    change fromRestriction (intoRestriction (e.hom.f n ≫ b)) = e.hom.f n ≫ b at h
    rw [h,←Category.assoc]
    have h' : e.inv.f n ≫ e.hom.f n = 𝟙 _ :=
      congrArg (fun F => HomologicalComplex.Hom.f F n) e.inv_hom_id
    rw [h',Category.id_comp]

theorem tensorCochainEquiv_zero (e : complexifyChain.obj K ≅ J) (n : ℕ) :
    tensorCochainEquiv e n 0 = 0 := by
  have hZero : fromRestriction (0 : QComplexCochain K n) = 0 := by
    apply complexify_hom_ext
    intro c z
    rw [fromRestriction_tmul]
    simp
  change e.inv.f n ≫ fromRestriction (0 : QComplexCochain K n) = 0
  rw [hZero,comp_zero]

/-- The equivalence identifies actual cocycles in both directions; its
degreewise differential compatibility was checked on the literal chains. -/
theorem tensorCochainEquiv_closed_iff (e : complexifyChain.obj K ≅ J) (n : ℕ)
    (a : QComplexCochain K n) :
    (J.sc n).f ≫ tensorCochainEquiv e n a = 0 ↔ (K.sc n).f ≫ a = 0 := by
  constructor
  · intro hc
    let p := (ComplexShape.down ℕ).prev n
    have h :
        tensorCochainEquiv e p ((K.sc n).f ≫ a) =
          tensorCochainEquiv e p 0 := by
      rw [tensorCochainEquiv_zero]
      change e.inv.f p ≫ fromRestriction (K.d p n ≫ a) = 0
      rw [fromRestriction_precompose,←Category.assoc]
      change (e.inv.f p ≫ (complexifyChain.obj K).d p n) ≫ fromRestriction a = 0
      rw [e.inv.comm,Category.assoc]
      exact hc
    exact (tensorCochainEquiv e p).injective h
  · exact tensorCochain_closed e n a

#print axioms tensorCochainEquiv
#print axioms tensorCochainEquiv_closed_iff
end KnotHolonomy.ContractRevision20261117.SourceForward0306.CurrentCoefficients
