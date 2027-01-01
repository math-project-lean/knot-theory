import P040ReuseLoop743OriginalShift
import P040ReuseRelative740ExcisionChain
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 100000
open CategoryTheory Limits
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Relative746
open KnotHolonomy.Handoff20261011.IntegralSingularLoopClass
open KnotHolonomy.Geometry.SurfaceHomology KnotHolonomy.Topology.SingularLoopClass
open Gauss730Coefficient
abbrev restrictChains := rationalRestriction.mapHomologicalComplex (ComplexShape.down ℕ)
abbrev integerPairSequence (P : TopPair) := P.singularChainComplexShortComplex integerCoefficient
abbrev rationalPairSequence (P : TopPair) := P.singularChainComplexShortComplex rationalCoefficient

def relativeCoefficientAmbient (P : TopPair) :
    (integerPairSequence P).X₂ ⟶ restrictChains.obj (rationalPairSequence P).X₂ :=
  integerRationalChainMap (TopCat.toSSet.obj P.fst)
def relativeCoefficientSubspace (P : TopPair) :
    (integerPairSequence P).X₁ ⟶ restrictChains.obj (rationalPairSequence P).X₁ :=
  integerRationalChainMap (TopCat.toSSet.obj P.snd)

/-- Actual inclusion square of the original Z and restricted Q free chains. -/
theorem relativeCoefficient_inclusion (P : TopPair) :
    (integerPairSequence P).f ≫ relativeCoefficientAmbient P =
      relativeCoefficientSubspace P ≫ restrictChains.map (rationalPairSequence P).f :=
  integerRationalChainMap_naturality (TopCat.toSSet.map P.map)

/-- Actual ambient coefficient map followed by original Q quotient kills the
original integral subspace chains, hence factors without any quotient choice. -/
theorem relativeCoefficient_annihilates (P : TopPair) :
    (integerPairSequence P).f ≫
      (relativeCoefficientAmbient P ≫ restrictChains.map (rationalPairSequence P).g) = 0 := by
  rw [←Category.assoc,relativeCoefficient_inclusion,Category.assoc,←Functor.map_comp,
    (rationalPairSequence P).zero,Functor.map_zero,comp_zero]

def relativeCoefficientChain (P : TopPair) :
    P.singularChainComplex integerCoefficient ⟶
      restrictChains.obj (P.singularChainComplex rationalCoefficient) :=
  (P.shortExact_singularChainComplexShortComplex integerCoefficient).gIsCokernel.desc
    (CokernelCofork.ofπ
      (relativeCoefficientAmbient P ≫ restrictChains.map (rationalPairSequence P).g)
      (relativeCoefficient_annihilates P))

/-- Original quotient endpoint square, not merely a degreewise candidate. -/
theorem relativeCoefficient_quotient (P : TopPair) :
    (integerPairSequence P).g ≫ relativeCoefficientChain P =
      relativeCoefficientAmbient P ≫ restrictChains.map (rationalPairSequence P).g := by
  exact (P.shortExact_singularChainComplexShortComplex integerCoefficient).gIsCokernel.fac
    (CokernelCofork.ofπ _ (relativeCoefficient_annihilates P)) WalkingParallelPair.one

/-- Actual morphism of the original pair short exact sequences, both now in
Z-module chain complexes; its quotient component is the true cokernel descent. -/
def relativeCoefficientSequence (P : TopPair) :
    integerPairSequence P ⟶ (rationalPairSequence P).map restrictChains where
  τ₁ := relativeCoefficientSubspace P
  τ₂ := relativeCoefficientAmbient P
  τ₃ := relativeCoefficientChain P
  comm₁₂ := (relativeCoefficient_inclusion P).symm
  comm₂₃ := (relativeCoefficient_quotient P).symm
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Relative746
