import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.DG01IntegralRationalPairNaturality
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set CategoryTheory CategoryTheory.Limits DifferentialGeometry.Topology
open KnotHolonomy.FullContracts20261013.ExceptionalPairing
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.DG01.RationalCap
variable {X : Type} [TopologicalSpace X]
abbrev subNative (A : Set X) := TopPair.ofSubset (X:= TopCat.of X) A
abbrev originalRelativeToQ (A : Set X) (k : ℕ) (c : Chain k X) :=
  ((rationalizeRelative A).f k).hom (((integralRelativeChainSequence A).g.f k).hom c)
/-- A relative rational cochain sees an original integral 4-simplex modulo
the actual subspace. Its scalar is exactly the relative value on that simplex's
original front half; output is the actual rationalized original back 2-face. -/
theorem original_relative_integral_simplex (A : Set X)
    (a : ((qSubsetPair A).chainComplex coeff).X 2 ⟶ coeff)
    (σ : integralSingularSimplex 4 X) :
    (relativeAWChains (subNative A) 2 2 a).hom (originalRelativeToQ A 4 (integralSimplexChain 4 σ)) =
      (a.hom (originalRelativeToQ A 2 (integralSimplexChain 2 (faceTwoOfFour false σ)))).down •
       fromIntegerBasis 2 (integralSimplexChain 2 (faceTwoOfFour true σ)) := by
  unfold originalRelativeToQ
  rw [rationalizeRelative_proj_simplex,rationalizeRelative_proj_simplex]
  have reduction := ConcreteCategory.congr_hom (relativeAWChains_π (subNative A) 2 2 a) (unitQ 4 σ)
  have original := actual_integral_generator_cap (pairπ (subNative A) 2 ≫ a) σ
  rw [awFront_original,awBack_original,fromIntegerBasis_simplex,fromIntegerBasis_simplex] at original
  exact reduction.trans original
#print axioms original_relative_integral_simplex
end KnotHolonomy.ContractRevision20261117.SourceForward0306.DG01.RationalCap
