import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.DG01IntegralRationalChainMap
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC20LiteralCapPairs
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
open CategoryTheory CategoryTheory.Limits DifferentialGeometry.Topology
open KnotHolonomy.FullContracts20261013.ExceptionalPairing
open KnotHolonomy.Handoff20261011.IntegralSingularLoopClass
open KnotHolonomy.Geometry.SurfaceHomology
open KnotHolonomy.Topology.SingularLoopClass
open scoped Simplicial
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC20Actual
open DG01.RationalCap
variable {X : Type} [TopologicalSpace X]

/-- Coefficient inclusion on the literal degree-zero-universe native modules. -/
def originalIntegerCoeffInclusion :
    integerCoefficient.{0} ⟶ asIntegerModule.obj rationalCoefficient.{0} :=
  ModuleCat.ofHom (X := integerCoefficient.{0}) (Y := asIntegerModule.obj rationalCoefficient.{0})
    { toFun := fun z => ULift.up (z.down : ℚ)
      map_add' := by
        intro z w
        apply ULift.ext
        change ((z.down + w.down : ℤ) : ℚ) = (z.down : ℚ) + (w.down : ℚ)
        simp
      map_smul' := by
        intro n z
        apply ULift.ext
        change ((n * z.down : ℤ) : ℚ) = (n : ℚ) * (z.down : ℚ)
        simp }

/-- The retained original degree formula: on the actual singular-set coproduct
it is the descendant of cast on each coefficient summand. -/
def originalIntegerQDegree (k : ℕ) :
    (integralSingularChains X).X k ⟶ asIntegerModule.obj ((chainComplexQ X).X k) :=
  Sigma.desc (fun σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋k⦌ =>
    originalIntegerCoeffInclusion ≫ asIntegerModule.map
      ((TopCat.toSSet.obj (TopCat.of X)).ιChainComplex (R := rationalCoefficient.{0}) σ))

theorem originalIntegerQDegree_on_simplex (k : ℕ) (σ : integralSingularSimplex k X) :
    (originalIntegerQDegree (X:=X) k).hom (integralSimplexChain k σ) = unitQ k σ := by
  let S := TopCat.toSSet.obj (TopCat.of X)
  have he : S.ιChainComplex (R:=integerCoefficient.{0}) σ ≫ originalIntegerQDegree (X:=X) k =
      originalIntegerCoeffInclusion ≫ asIntegerModule.map (S.ιChainComplex (R:=rationalCoefficient.{0}) σ) := by
    simp [originalIntegerQDegree,SSet.ιChainComplex,S]
  have h := ConcreteCategory.congr_hom he (ULift.up (1:ℤ))
  change (originalIntegerQDegree (X:=X) k).hom (integralSimplexChain k σ) =
    (S.ιChainComplex (R:=rationalCoefficient.{0}) σ).hom (ULift.up ((1:ℤ):ℚ)) at h
  exact h

theorem originalIntegerQDegree_eq_current (k : ℕ) :
    originalIntegerQDegree (X:=X) k = (basisCoefficientChain X).f k := by
  have he : (originalIntegerQDegree (X:=X) k).hom.toAddMonoidHom =
      ((basisCoefficientChain X).f k).hom.toAddMonoidHom :=
    integerBasis_ext _ _ (fun σ =>
      (originalIntegerQDegree_on_simplex k σ).trans (basisCoefficientChain_generators k σ).symm)
  ext c
  exact DFunLike.congr_fun he c

#print axioms originalIntegerQDegree_on_simplex
#print axioms originalIntegerQDegree_eq_current
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC20Actual
