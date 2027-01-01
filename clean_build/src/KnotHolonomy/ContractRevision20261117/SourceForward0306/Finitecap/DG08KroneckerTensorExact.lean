import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.DG08KroneckerChainEvaluation
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.DG08CurrentTensorSingularHomology

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.CurrentCoefficients

theorem tensorCocycle_condition (S : ShortComplex (ModuleCat.{0} ℚ))
    (a : S.X₂ ⟶ restrictComplex.obj complexCoefficient) (ha : S.f ≫ a = 0) :
    (S.map complexify).f ≫ fromRestriction a = 0 := by
  change complexify.map S.f ≫ fromRestriction a = 0
  rw [←fromRestriction_precompose,ha]
  apply complexify_hom_ext
  intro c v
  rw [fromRestriction_tmul]
  simp

private theorem canonicalData_π (S : ShortComplex (ModuleCat.{0} ℚ)) :
    S.homologyData.left.cyclesIso.inv ≫ S.homologyπ = S.homologyData.left.π := by
  let D := S.homologyData.left
  have hD : D.homologyIso = Iso.refl S.homology := by
    change D.leftHomologyIso.symm ≪≫ D.leftHomologyIso = Iso.refl _
    simp
  have h := D.π_comp_homologyIso_inv S
  rw [hD,Iso.refl_inv] at h
  erw [Category.comp_id] at h
  exact h.symm

/-- Kronecker evaluation commutes with exact scalar extension itself, above
the separate natural change of chain models. The proof uses the same
transported homology-data quotient as the main coefficient isomorphism. -/
theorem tensorKronecker_exact (S : ShortComplex (ModuleCat.{0} ℚ))
    (a : S.X₂ ⟶ restrictComplex.obj complexCoefficient) (ha : S.f ≫ a = 0) :
    (S.mapHomologyIso complexify).inv ≫
      chainKronecker (S.map complexify) (fromRestriction a) (tensorCocycle_condition S a ha) =
    fromRestriction (chainKronecker S a ha) := by
  let D := S.homologyData.left
  let E := D.map complexify
  apply (cancel_epi (complexify.map D.π)).mp
  have hπ : complexify.map D.π ≫ (S.mapHomologyIso complexify).inv =
      E.cyclesIso.inv ≫ (S.map complexify).homologyπ :=
    ShortComplex.LeftHomologyData.π_comp_homologyIso_inv _ E
  have hQ : D.π ≫ chainKronecker S a ha = D.i ≫ a := by
    rw [←canonicalData_π S,Category.assoc,chainKronecker_π,←Category.assoc]
    rw [D.cyclesIso_inv_comp_iCycles]
  rw [←Category.assoc,hπ,Category.assoc,chainKronecker_π,
    ←Category.assoc,E.cyclesIso_inv_comp_iCycles]
  change complexify.map D.i ≫ fromRestriction a = _
  rw [←fromRestriction_precompose,←fromRestriction_precompose,hQ]

theorem tensorKronecker_exact_eval (S : ShortComplex (ModuleCat.{0} ℚ))
    (a : S.X₂ ⟶ restrictComplex.obj complexCoefficient) (ha : S.f ≫ a = 0)
    (c : ℂ) (z : S.homology) :
    chainKronecker (S.map complexify) (fromRestriction a) (tensorCocycle_condition S a ha)
      ((S.mapHomologyIso complexify).inv (c ⊗ₜ[ℚ] z)) =
    c • (show complexCoefficient from chainKronecker S a ha z) := by
  have h := congrArg (fun f : complexify.obj S.homology ⟶ complexCoefficient =>
    f (c ⊗ₜ[ℚ] z)) (tensorKronecker_exact S a ha)
  exact h.trans (fromRestriction_tmul _ _ _)

#print axioms tensorKronecker_exact
#print axioms tensorKronecker_exact_eval
end KnotHolonomy.ContractRevision20261117.SourceForward0306.CurrentCoefficients
