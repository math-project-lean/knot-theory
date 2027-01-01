import P040ReuseRelative746Connecting
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 100000
open CategoryTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Relative746
open KnotHolonomy.Handoff20261011.IntegralSingularLoopClass
open KnotHolonomy.Geometry.SurfaceHomology
open Gauss730Coefficient

theorem relativeCoefficient_pair_naturality {P R : TopPair} (f : P ⟶ R) :
    TopPair.singularChainComplexMap f integerCoefficient ≫ relativeCoefficientChain R =
      relativeCoefficientChain P ≫ restrictChains.map (TopPair.singularChainComplexMap f rationalCoefficient) := by
  let := (P.shortExact_singularChainComplexShortComplex integerCoefficient).epi_g
  apply (cancel_epi (integerPairSequence P).g).mp
  have hz := TopPair.singularChainComplexπ_pair_naturality f integerCoefficient
  have hq := TopPair.singularChainComplexπ_pair_naturality f rationalCoefficient
  have hc := integerRationalChainMap_naturality (TopCat.toSSet.map (TopPair.Hom.fst f))
  change SSet.chainComplexMap (TopCat.toSSet.map (TopPair.Hom.fst f)) integerCoefficient ≫
      relativeCoefficientAmbient R = relativeCoefficientAmbient P ≫
      restrictChains.map (SSet.chainComplexMap (TopCat.toSSet.map (TopPair.Hom.fst f)) rationalCoefficient) at hc
  rw [←Category.assoc,←hz,Category.assoc,relativeCoefficient_quotient,
    ←Category.assoc,hc,Category.assoc,←Functor.map_comp,hq,Functor.map_comp,
    ←Category.assoc,←relativeCoefficient_quotient,Category.assoc]

/-- Original e2 ordered-cover excision commutes with the ACTUAL relative
coefficient map, including its cokernel construction. -/
theorem originalExcision_coefficient :
    TopPair.singularChainComplexMap Relative740.actualExcision integerCoefficient ≫
      relativeCoefficientChain Relative740.actualLocalPair =
    relativeCoefficientChain Relative740.actualNorthPair ≫
      restrictChains.map (TopPair.singularChainComplexMap Relative740.actualExcision rationalCoefficient) :=
  relativeCoefficient_pair_naturality Relative740.actualExcision
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Relative746
