import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.DG08CurrentRelativeCokernel
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.DG08CurrentTensorSingularHomology

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory CategoryTheory.Limits
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.CurrentCoefficients
open KnotHolonomy.Geometry.SurfaceHomology

abbrev rqCoeff := rationalCoefficient.{0}
abbrev ccCoeff := complexCoefficient

/-- Use the actual tensor-simplex comparison for every SSet, so the
same proof also applies to the literal SC20 smooth subcomplex. -/
def tensorSSetActualNat :
    (SSet.chainComplexFunctor (ModuleCat.{0} ℚ)).obj rqCoeff ⋙ complexifyChain ≅
    (SSet.chainComplexFunctor (ModuleCat.{0} ℂ)).obj ccCoeff :=
  (tensorSSetNat rqCoeff).symm ≪≫ (SSet.chainComplexFunctor (ModuleCat.{0} ℂ)).mapIso complexUnitIso

private abbrev arrowQ (P : SSetPair.{0}) := SSet.chainComplexMap P.hom rqCoeff
private abbrev arrowC (P : SSetPair.{0}) := SSet.chainComplexMap P.hom ccCoeff

private theorem tensorPairArrow (P : SSetPair.{0}) :
    complexifyChain.map (arrowQ P) ≫ (tensorSSetActualNat.app P.right).hom =
      (tensorSSetActualNat.app P.left).hom ≫ arrowC P :=
  tensorSSetActualNat.hom.naturality P.hom

/-- Actual relative singular chains are the native simplicial quotient.
The scalar comparison is induced by the same maps on left/right chains. -/
def tensorPairChainIso (P : SSetPair.{0}) :
    complexifyChain.obj (P.chainComplex rqCoeff) ≅ P.chainComplex ccCoeff :=
  complexifyChain.mapIso (pairChainQuotient P rqCoeff) ≪≫
    PreservesCokernel.iso complexifyChain (arrowQ P) ≪≫
    tensorCokernelSquare _ _ (tensorSSetActualNat.app P.left)
      (tensorSSetActualNat.app P.right) (tensorPairArrow P) ≪≫
    (pairChainQuotientC P ccCoeff).symm

private theorem map_cokernel_π_tensor (P : SSetPair.{0}) :
    complexifyChain.map (cokernel.π (arrowQ P)) ≫
        (PreservesCokernel.iso complexifyChain (arrowQ P)).hom =
      cokernel.π (complexifyChain.map (arrowQ P)) := by
  apply (cancel_mono (PreservesCokernel.iso complexifyChain (arrowQ P)).inv).mp
  simp [PreservesCokernel.iso_inv]

theorem tensorPairChainIso_π (P : SSetPair.{0}) :
    complexifyChain.map (P.chainComplexπ rqCoeff) ≫ (tensorPairChainIso P).hom =
      (tensorSSetActualNat.app P.right).hom ≫ P.chainComplexπ ccCoeff := by
  apply (cancel_mono (pairChainQuotientC P ccCoeff).hom).mp
  simp only [tensorPairChainIso,Iso.trans_hom,Functor.mapIso_hom,Iso.symm_hom,
    Category.assoc,Iso.inv_hom_id,Category.comp_id,pairChainQuotientC_π,pairChainQuotientC_π_assoc]
  rw [←Category.assoc (complexifyChain.map (P.chainComplexπ rqCoeff)),
    ←Functor.map_comp,pairChainQuotient_π]
  rw [←Category.assoc (complexifyChain.map (cokernel.π (arrowQ P))),
    map_cokernel_π_tensor,tensorCokernelSquare_π]

private theorem relativeQπ_natural {P T : SSetPair.{0}} (f : P ⟶ T) :
    SSet.chainComplexMap f.right rqCoeff ≫ T.chainComplexπ rqCoeff =
      P.chainComplexπ rqCoeff ≫ SSetPair.chainComplexMap f rqCoeff :=
  ((SSetPair.chainComplexFunctorπ (ModuleCat.{0} ℚ)).app rqCoeff).naturality f

private theorem relativeCπ_natural {P T : SSetPair.{0}} (f : P ⟶ T) :
    SSet.chainComplexMap f.right ccCoeff ≫ T.chainComplexπ ccCoeff =
      P.chainComplexπ ccCoeff ≫ SSetPair.chainComplexMap f ccCoeff :=
  ((SSetPair.chainComplexFunctorπ (ModuleCat.{0} ℂ)).app ccCoeff).naturality f

theorem tensorPairChainIso_natural {P T : SSetPair.{0}} (f : P ⟶ T) :
    complexifyChain.map (SSetPair.chainComplexMap f rqCoeff) ≫ (tensorPairChainIso T).hom =
      (tensorPairChainIso P).hom ≫ SSetPair.chainComplexMap f ccCoeff := by
  apply (cancel_epi (complexifyChain.map (P.chainComplexπ rqCoeff))).mp
  have h : complexifyChain.map (SSet.chainComplexMap f.right rqCoeff) ≫
      (tensorSSetActualNat.app T.right).hom =
        (tensorSSetActualNat.app P.right).hom ≫ SSet.chainComplexMap f.right ccCoeff :=
    tensorSSetActualNat.hom.naturality f.right
  calc
    _ = complexifyChain.map (P.chainComplexπ rqCoeff ≫ SSetPair.chainComplexMap f rqCoeff) ≫
          (tensorPairChainIso T).hom := by rw [Functor.map_comp,Category.assoc]
    _ = complexifyChain.map (SSet.chainComplexMap f.right rqCoeff) ≫
          (tensorSSetActualNat.app T.right).hom ≫ T.chainComplexπ ccCoeff := by
          rw [←relativeQπ_natural f,Functor.map_comp,Category.assoc,tensorPairChainIso_π]
    _ = (tensorSSetActualNat.app P.right).hom ≫ P.chainComplexπ ccCoeff ≫
          SSetPair.chainComplexMap f ccCoeff := by
          rw [←Category.assoc,h,Category.assoc,relativeCπ_natural f]
    _ = _ := by rw [←Category.assoc,←tensorPairChainIso_π,Category.assoc]

#print axioms tensorPairChainIso
#print axioms tensorPairChainIso_π
#print axioms tensorPairChainIso_natural
end KnotHolonomy.ContractRevision20261117.SourceForward0306.CurrentCoefficients
