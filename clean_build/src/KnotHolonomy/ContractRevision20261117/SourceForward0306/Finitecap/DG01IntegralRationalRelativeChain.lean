import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.DG01IntegralRationalChainMap
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory CategoryTheory.Limits DifferentialGeometry.Topology
open KnotHolonomy.FullContracts20261013.ExceptionalPairing
open scoped Simplicial
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.DG01.RationalCap
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
abbrev qSubsetPair (A : Set X) := TopPair.toSSetPair.obj (TopPair.ofSubset (X := TopCat.of X) A)
abbrev qSubsetπ (A : Set X) := (qSubsetPair A).chainComplexπ coeff

theorem basisCoefficient_relative_zero (A : Set X) :
    integralSingularChainMap (singularSubspaceInclusion A) ≫ basisCoefficientChain X ≫
      asIntegerComplex.map (qSubsetπ A) = 0 := by
  rw [←Category.assoc,basisCoefficientChain_natural,Category.assoc,←Functor.map_comp]
  have h : qPush (TopCat.ofHom (singularSubspaceInclusion A)) ≫ qSubsetπ A = 0 :=
    ((qSubsetPair A).cokernelCoforkChainComplex coeff).condition
  rw [h,Functor.map_zero,comp_zero]
def rationalizeRelative (A : Set X) : integralRelativeChains A ⟶
    asIntegerComplex.obj ((qSubsetPair A).chainComplex coeff) :=
  cokernel.desc _ _ (basisCoefficient_relative_zero A)

theorem rationalizeRelative_proj (A : Set X) :
    (integralRelativeChainSequence A).g ≫ rationalizeRelative A =
        basisCoefficientChain X ≫ asIntegerComplex.map (qSubsetπ A) :=
  cokernel.π_desc _ _ _

theorem rationalizeRelative_proj_simplex (A : Set X) (k : ℕ) (σ : integralSingularSimplex k X) :
    ((rationalizeRelative A).f k).hom (((integralRelativeChainSequence A).g.f k).hom (integralSimplexChain k σ)) =
      ((qSubsetπ A).f k).hom (unitQ k σ) := by
  have h := congrArg (fun f : integralSingularChains X ⟶ asIntegerComplex.obj ((qSubsetPair A).chainComplex coeff) => (f.f k).hom (integralSimplexChain k σ)) (rationalizeRelative_proj A)
  exact h.trans (congrArg ((qSubsetπ A).f k).hom (basisCoefficientChain_generators k σ))
#print axioms rationalizeRelative
#print axioms rationalizeRelative_proj_simplex
end KnotHolonomy.ContractRevision20261117.SourceForward0306.DG01.RationalCap
