import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.DG08CurrentRelativeTensorComparison

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.CurrentCoefficients

abbrev complexChainHomology (n : ℕ) :=
  HomologicalComplex.homologyFunctor (ModuleCat.{0} ℂ) (ComplexShape.down ℕ) n

/-- Relative homology uses the actual relative simplicial quotient, so
including or collapsing the boundary is not silently replaced. -/
def tensorPairHomologyIso (P : SSetPair.{0}) (n : ℕ) :
    complexify.obj ((P.chainComplex rqCoeff).homology n) ≅ (P.chainComplex ccCoeff).homology n :=
  ((tensorHomologyNat n).app (P.chainComplex rqCoeff)).symm ≪≫
    (complexChainHomology n).mapIso (tensorPairChainIso P)

theorem tensorPairHomologyIso_natural {P T : SSetPair.{0}} (f : P ⟶ T) (n : ℕ) :
    complexify.map (HomologicalComplex.homologyMap (SSetPair.chainComplexMap f rqCoeff) n) ≫
      (tensorPairHomologyIso T n).hom =
    (tensorPairHomologyIso P n).hom ≫
      HomologicalComplex.homologyMap (SSetPair.chainComplexMap f ccCoeff) n := by
  let H := complexChainHomology n
  let p := SSetPair.chainComplexMap f rqCoeff
  let q := SSetPair.chainComplexMap f ccCoeff
  have h := (tensorHomologyNat n).inv.naturality p
  change complexify.map (HomologicalComplex.homologyMap p n) ≫ ((tensorHomologyNat n).app _).inv =
    ((tensorHomologyNat n).app _).inv ≫ H.map (complexifyChain.map p) at h
  have h2 := congrArg (fun k => H.map k) (tensorPairChainIso_natural f)
  simp only [Functor.map_comp] at h2
  change complexify.map (HomologicalComplex.homologyMap p n) ≫
    (((tensorHomologyNat n).app (T.chainComplex rqCoeff)).inv ≫ H.map (tensorPairChainIso T).hom) =
    (((tensorHomologyNat n).app (P.chainComplex rqCoeff)).inv ≫ H.map (tensorPairChainIso P).hom) ≫ H.map q
  rw [←Category.assoc,h,Category.assoc]
  erw [h2]
  rw [Category.assoc]

#print axioms tensorPairHomologyIso
#print axioms tensorPairHomologyIso_natural
end KnotHolonomy.ContractRevision20261117.SourceForward0306.CurrentCoefficients
