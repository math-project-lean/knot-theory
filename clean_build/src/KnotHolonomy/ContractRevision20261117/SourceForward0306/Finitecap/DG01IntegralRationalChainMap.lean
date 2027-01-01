import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.DG01ArbitraryRationalIntegralReadback
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory CategoryTheory.Limits DifferentialGeometry.Topology
open KnotHolonomy.FullContracts20261013.ExceptionalPairing
open scoped Simplicial
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.DG01.RationalCap
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
/-- Underlying additive group with its canonical ℤ module, no adjunction or
preservation of homology is assumed. -/
def asIntegerModule : ModuleCat.{0} ℚ ⥤ ModuleCat.{0} ℤ where
  obj V := ModuleCat.of ℤ V
  map f := ModuleCat.ofHom f.hom.toAddMonoidHom.toIntLinearMap
  map_id V := by ext v;rfl
  map_comp f g := by ext v;rfl
instance : asIntegerModule.PreservesZeroMorphisms where
  map_zero _ _ := by ext v;rfl
abbrev asIntegerComplex := asIntegerModule.mapHomologicalComplex (ComplexShape.down ℕ)
def basisCoefficientDegree (k : ℕ) :
    (integralSingularChains X).X k ⟶ asIntegerModule.obj ((awQChains (TopCat.of X)).X k) :=
  ModuleCat.ofHom ((integralSingularChainBasis k X).constr ℕ (fun σ => unitQ k σ))
def basisCoefficientChain (X : Type) [TopologicalSpace X] :
    integralSingularChains X ⟶ asIntegerComplex.obj (awQChains (TopCat.of X)) where
  f := basisCoefficientDegree
  comm' i j hij := by
    change j+1=i at hij
    subst i
    ext c
    exact fromIntegerBasis_boundary j c

theorem basisCoefficientChain_natural (f : C(X,Y)) :
    integralSingularChainMap f ≫ basisCoefficientChain Y =
      basisCoefficientChain X ≫ asIntegerComplex.map (qPush (TopCat.ofHom f)) := by
  ext k c
  exact (fromIntegerBasis_natural f k c).symm
theorem basisCoefficientChain_generators (k : ℕ) (σ : integralSingularSimplex k X) :
    ((basisCoefficientChain X).f k).hom (integralSimplexChain k σ) = unitQ k σ :=
  fromIntegerBasis_simplex k σ
#print axioms basisCoefficientChain
#print axioms basisCoefficientChain_natural
end KnotHolonomy.ContractRevision20261117.SourceForward0306.DG01.RationalCap
