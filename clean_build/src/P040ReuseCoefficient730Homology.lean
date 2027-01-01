import P040ReuseCoefficient730Chain
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 100000
set_option maxRecDepth 1024
open CategoryTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Gauss730Coefficient
open KnotHolonomy.Handoff20261011.IntegralSingularLoopClass
open KnotHolonomy.Geometry.SurfaceHomology
universe u

def integerRationalHomologyMap (X : SSet.{u}) (n : ℕ) :
    X.homology integerCoefficient n ⟶ rationalRestriction.obj (X.homology rationalCoefficient n) :=
  HomologicalComplex.homologyMap (integerRationalChainMap X) n ≫
    (((X.chainComplex rationalCoefficient).sc n).mapHomologyIso rationalRestriction).hom

theorem integerRationalHomologyMap_naturality {X Y : SSet.{u}} (f : X ⟶ Y) (n : ℕ) :
    SSet.homologyMap f integerCoefficient n ≫ integerRationalHomologyMap Y n =
      integerRationalHomologyMap X n ≫ rationalRestriction.map (SSet.homologyMap f rationalCoefficient n) := by
  let H := HomologicalComplex.homologyFunctor (ModuleCat.{u} ℤ) (ComplexShape.down ℕ) n
  have h := congrArg (fun g => H.map g) (integerRationalChainMap_naturality f)
  simp only [Functor.map_comp] at h
  have q := ShortComplex.mapHomologyIso_hom_naturality
    ((HomologicalComplex.shortComplexFunctor (ModuleCat.{u} ℚ) (ComplexShape.down ℕ) n).map
      (SSet.chainComplexMap f rationalCoefficient)) rationalRestriction
  change SSet.homologyMap f integerCoefficient n ≫ HomologicalComplex.homologyMap (integerRationalChainMap Y) n =
    HomologicalComplex.homologyMap (integerRationalChainMap X) n ≫
      HomologicalComplex.homologyMap ((rationalRestriction.mapHomologicalComplex (ComplexShape.down ℕ)).map
        (SSet.chainComplexMap f rationalCoefficient)) n at h
  change HomologicalComplex.homologyMap ((rationalRestriction.mapHomologicalComplex (ComplexShape.down ℕ)).map
        (SSet.chainComplexMap f rationalCoefficient)) n ≫
      (((Y.chainComplex rationalCoefficient).sc n).mapHomologyIso rationalRestriction).hom =
    (((X.chainComplex rationalCoefficient).sc n).mapHomologyIso rationalRestriction).hom ≫
      rationalRestriction.map (SSet.homologyMap f rationalCoefficient n) at q
  unfold integerRationalHomologyMap
  erw [←Category.assoc,h,Category.assoc,q,Category.assoc]
  rfl
#print axioms integerRationalHomologyMap
#print axioms integerRationalHomologyMap_naturality
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Gauss730Coefficient
