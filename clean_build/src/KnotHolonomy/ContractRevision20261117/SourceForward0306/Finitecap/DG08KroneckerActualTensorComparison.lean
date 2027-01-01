import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.DG08KroneckerTensorExact
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.DG08CurrentRelativeTensorHomology

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.CurrentCoefficients
variable {K : ChainComplex (ModuleCat.{0} ℚ) ℕ} {J : ChainComplex (ModuleCat.{0} ℂ) ℕ}

theorem tensorCochain_closed (e : complexifyChain.obj K ≅ J) (n : ℕ)
    (a : QComplexCochain K n) (ha : (K.sc n).f ≫ a = 0) :
    (J.sc n).f ≫ tensorCochain e n a = 0 := by
  let p := (ComplexShape.down ℕ).prev n
  have h := tensorCocycle_condition (K.sc n) a ha
  change complexify.map (K.d p n) ≫ fromRestriction a = 0 at h
  unfold tensorCochain
  change J.d p n ≫ (e.inv.f n ≫ fromRestriction a) = _
  rw [←Category.assoc,←e.inv.comm,Category.assoc]
  change e.inv.f p ≫ (complexify.map (K.d p n) ≫ fromRestriction a) = _
  rw [h,comp_zero]

/-- Kronecker evaluation after the literal tensor-and-chain comparison.
The cocycle is allowed to take genuinely complex values on the exact
rational chains. This is a complex evaluation, not a formal rank check. -/
theorem tensorKronecker_with_chainIso (e : complexifyChain.obj K ≅ J) (n : ℕ)
    (a : QComplexCochain K n) (ha : (K.sc n).f ≫ a = 0) (c : ℂ) (z : K.homology n) :
    chainKronecker (J.sc n) (tensorCochain e n a) (tensorCochain_closed e n a ha)
      (HomologicalComplex.homologyMap e.hom n (((tensorHomologyNat n).app K).inv (c ⊗ₜ[ℚ] z))) =
      c • (show complexCoefficient from chainKronecker (K.sc n) a ha z) := by
  let S := K.sc n
  let T := J.sc n
  let ϕ : S.map complexify ⟶ T :=
    (HomologicalComplex.shortComplexFunctor (ModuleCat.{0} ℂ) (ComplexShape.down ℕ) n).map e.hom
  let b := tensorCochain e n a
  have hb : T.f ≫ b = 0 := tensorCochain_closed e n a ha
  have hϕ : ϕ.τ₂ ≫ b = fromRestriction a := by
    change e.hom.f n ≫ (e.inv.f n ≫ fromRestriction a) = _
    rw [←Category.assoc]
    have hi : e.hom.f n ≫ e.inv.f n = 𝟙 _ :=
      congrArg (fun f => HomologicalComplex.Hom.f f n) e.hom_inv_id
    rw [hi,Category.id_comp]
  have hEval := chainKronecker_natural (S.map complexify) ϕ b hb
  have hEval' : chainKronecker (S.map complexify) (fromRestriction a) (tensorCocycle_condition S a ha) =
      ShortComplex.homologyMap ϕ ≫ chainKronecker T b hb := by
    apply (cancel_epi (S.map complexify).homologyπ).mp
    rw [←hEval,chainKronecker_π,chainKronecker_π,hϕ]
  change (ShortComplex.homologyMap ϕ ≫ chainKronecker T b hb)
      ((S.mapHomologyIso complexify).inv (c ⊗ₜ[ℚ] z)) = _
  rw [←hEval']
  exact tensorKronecker_exact_eval S a ha c z

/-- Actual relative quotient specialization for PD12: no hidden
replacement of the native pair or its complex coefficient module. -/
theorem tensorPairKronecker_evaluation (P : SSetPair.{0}) (n : ℕ)
    (a : QComplexCochain (P.chainComplex rqCoeff) n)
    (ha : ((P.chainComplex rqCoeff).sc n).f ≫ a = 0)
    (c : ℂ) (z : (P.chainComplex rqCoeff).homology n) :
    chainKronecker ((P.chainComplex ccCoeff).sc n) (tensorCochain (tensorPairChainIso P) n a)
      (tensorCochain_closed (tensorPairChainIso P) n a ha)
      ((tensorPairHomologyIso P n).hom (c ⊗ₜ[ℚ] z)) =
      c • (show complexCoefficient from chainKronecker ((P.chainComplex rqCoeff).sc n) a ha z) :=
  tensorKronecker_with_chainIso (tensorPairChainIso P) n a ha c z

#print axioms tensorKronecker_with_chainIso
#print axioms tensorPairKronecker_evaluation
end KnotHolonomy.ContractRevision20261117.SourceForward0306.CurrentCoefficients
