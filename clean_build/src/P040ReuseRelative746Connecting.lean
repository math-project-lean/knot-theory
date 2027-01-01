import P040ReuseRelative746Chain
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 100000
open CategoryTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Relative746
open KnotHolonomy.Handoff20261011.IntegralSingularLoopClass
open KnotHolonomy.Geometry.SurfaceHomology

theorem restrictedRationalSequence_shortExact (P : TopPair) :
    ((rationalPairSequence P).map restrictChains).ShortExact :=
  (P.shortExact_singularChainComplexShortComplex rationalCoefficient).map restrictChains

/-- Genuine actual connecting-map square over Z, after restriction of the Q
sequence. No connecting-map compatibility is an input premise. -/
theorem relativeCoefficient_connecting (P : TopPair) :
    (P.shortExact_singularChainComplexShortComplex integerCoefficient).δ 2 1 rfl ≫
      HomologicalComplex.homologyMap (relativeCoefficientSubspace P) 1 =
    HomologicalComplex.homologyMap (relativeCoefficientChain P) 2 ≫
      (restrictedRationalSequence_shortExact P).δ 2 1 rfl :=
  HomologicalComplex.HomologySequence.δ_naturality (relativeCoefficientSequence P)
    (P.shortExact_singularChainComplexShortComplex integerCoefficient)
    (restrictedRationalSequence_shortExact P) 2 1 rfl

/-- Same actual square specialized to the original e2-pole ordered north pair. -/
theorem originalNorthPair_coefficient_connecting :
    (Relative740.actualNorthPair.shortExact_singularChainComplexShortComplex integerCoefficient).δ 2 1 rfl ≫
      HomologicalComplex.homologyMap (relativeCoefficientSubspace Relative740.actualNorthPair) 1 =
    HomologicalComplex.homologyMap (relativeCoefficientChain Relative740.actualNorthPair) 2 ≫
      (restrictedRationalSequence_shortExact Relative740.actualNorthPair).δ 2 1 rfl :=
  relativeCoefficient_connecting Relative740.actualNorthPair
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Relative746
