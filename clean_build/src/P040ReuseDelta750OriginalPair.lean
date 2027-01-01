import P040ReuseDelta750Comparison
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 100000
open CategoryTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Delta750
open KnotHolonomy.Handoff20261011.IntegralSingularLoopClass
open KnotHolonomy.Geometry.SurfaceHomology
open Gauss730Coefficient Relative746

def relativeCoefficientHomology (P : TopPair) (n : ℕ) :
    P.singularHomology integerCoefficient n ⟶
      rationalRestriction.obj (P.singularHomology rationalCoefficient n) :=
  HomologicalComplex.homologyMap (relativeCoefficientChain P) n ≫
    (homologyComparison (P.singularChainComplex rationalCoefficient) n).hom

/-- Actual integral/rational pair connecting maps, now with canonical homology
comparison inserted: no restricted-Q δ remains in the conclusion. -/
theorem originalPair_coefficient_delta (P : TopPair) :
    P.singularHomologyδ integerCoefficient 2 1 rfl ≫
      integerRationalHomologyMap (TopCat.toSSet.obj P.snd) 1 =
    relativeCoefficientHomology P 2 ≫
      rationalRestriction.map (P.singularHomologyδ rationalCoefficient 2 1 rfl) := by
  change (P.shortExact_singularChainComplexShortComplex integerCoefficient).δ 2 1 rfl ≫
    (HomologicalComplex.homologyMap (relativeCoefficientSubspace P) 1 ≫
      (homologyComparison (rationalPairSequence P).X₁ 1).hom) = _
  rw [←Category.assoc,relativeCoefficient_connecting,Category.assoc,
    restricted_delta_comparison (rationalPairSequence P)
      (P.shortExact_singularChainComplexShortComplex rationalCoefficient)]
  rfl

theorem actualOriginalNorthPair_coefficient_delta :
    Relative740.actualNorthPair.singularHomologyδ integerCoefficient 2 1 rfl ≫
      integerRationalHomologyMap (TopCat.toSSet.obj Relative740.actualNorthPair.snd) 1 =
    relativeCoefficientHomology Relative740.actualNorthPair 2 ≫
      rationalRestriction.map (Relative740.actualNorthPair.singularHomologyδ rationalCoefficient 2 1 rfl) :=
  originalPair_coefficient_delta Relative740.actualNorthPair
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Delta750
