import P040ReuseSphere754RationalBoundary
import P040ReuseCoefficient730ActualGauss
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 100000
open CategoryTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Sphere754
open KnotHolonomy.Handoff20261011.IntegralSingularLoopClass
open KnotHolonomy.Geometry.SurfaceHomology
open Gauss730Coefficient Gauss730Actual Relative746 Delta750

theorem coefficientHomology_quotient (P : TopPair) (n : ℕ) :
    P.singularHomologyπ integerCoefficient n ≫ relativeCoefficientHomology P n =
      integerRationalHomologyMap (TopCat.toSSet.obj P.fst) n ≫
        rationalRestriction.map (P.singularHomologyπ rationalCoefficient n) := by
  have q := ShortComplex.mapHomologyIso_hom_naturality
    ((HomologicalComplex.shortComplexFunctor (ModuleCat ℚ) (ComplexShape.down ℕ) n).map
      (P.singularChainComplexπ rationalCoefficient)) rationalRestriction
  change HomologicalComplex.homologyMap (restrictChains.map (P.singularChainComplexπ rationalCoefficient)) n ≫
    (homologyComparison (P.singularChainComplex rationalCoefficient) n).hom =
      (homologyComparison (rationalPairSequence P).X₂ n).hom ≫
        rationalRestriction.map (P.singularHomologyπ rationalCoefficient n) at q
  unfold relativeCoefficientHomology integerRationalHomologyMap
  change HomologicalComplex.homologyMap (P.singularChainComplexπ integerCoefficient) n ≫
    (HomologicalComplex.homologyMap (relativeCoefficientChain P) n ≫ _) = _
  erw [←Category.assoc,←HomologicalComplex.homologyMap_comp,relativeCoefficient_quotient,
    HomologicalComplex.homologyMap_comp,Category.assoc,q,←Category.assoc]

theorem coefficientHomology_pair_naturality {P R : TopPair} (f : P ⟶ R) (n : ℕ) :
    TopPair.singularHomologyMap f integerCoefficient n ≫ relativeCoefficientHomology R n =
      relativeCoefficientHomology P n ≫ rationalRestriction.map (TopPair.singularHomologyMap f rationalCoefficient n) := by
  have q := ShortComplex.mapHomologyIso_hom_naturality
    ((HomologicalComplex.shortComplexFunctor (ModuleCat ℚ) (ComplexShape.down ℕ) n).map
      (TopPair.singularChainComplexMap f rationalCoefficient)) rationalRestriction
  change HomologicalComplex.homologyMap (restrictChains.map (TopPair.singularChainComplexMap f rationalCoefficient)) n ≫
      (homologyComparison (R.singularChainComplex rationalCoefficient) n).hom =
    (homologyComparison (P.singularChainComplex rationalCoefficient) n).hom ≫
      rationalRestriction.map (TopPair.singularHomologyMap f rationalCoefficient n) at q
  unfold relativeCoefficientHomology
  change HomologicalComplex.homologyMap (TopPair.singularChainComplexMap f integerCoefficient) n ≫
    (HomologicalComplex.homologyMap (relativeCoefficientChain R) n ≫ _) = _
  erw [←Category.assoc,←HomologicalComplex.homologyMap_comp,relativeCoefficient_pair_naturality,
    HomologicalComplex.homologyMap_comp,Category.assoc,q,←Category.assoc]

/-- Direct actual absolute-generator application: excision of the coefficient
class constructed from the ORIGINAL native north class is exactly the local
projection of the ORIGINAL outward sphere coefficient image. -/
theorem originalNorthGeneratorQ_local :
    TopPair.singularHomologyMap
      (TopPair.excisionMap (X:=TopCat.of KnotHolonomy.Handoff20261011.TargetLinkingGaussMap.Sphere2) manuscriptB manuscriptA)
      rationalCoefficient 2 originalNorthGeneratorQ =
    (originalPair manuscriptA).singularHomologyπ rationalCoefficient 2 originalOutwardSphereCoefficientQ := by
  have h := congrArg (fun f => f originalNorthGenerator)
    (coefficientHomology_pair_naturality
      (TopPair.excisionMap (X:=TopCat.of KnotHolonomy.Handoff20261011.TargetLinkingGaussMap.Sphere2) manuscriptB manuscriptA) 2)
  change relativeCoefficientHomology (originalPair manuscriptA) 2
    (TopPair.singularHomologyMap _ integerCoefficient 2 originalNorthGenerator) = _ at h
  have q := congrArg (fun f => f KnotHolonomy.Handoff20261011.IntegralHurewiczSphereEquator.sphere2EquatorGeneratorZ)
    (coefficientHomology_quotient (originalPair manuscriptA) 2)
  exact h.symm.trans ((congrArg (fun z => relativeCoefficientHomology (originalPair manuscriptA) 2 z)
    originalNorthGenerator_local).trans q)
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Sphere754
