import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.DG01IntegralRationalCapCompatibility
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.DG01RetainedIntegralFaces
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory CategoryTheory.Limits DifferentialGeometry.Topology
open KnotHolonomy.FullContracts20261013.ExceptionalPairing
open scoped Simplicial
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.DG01.RationalCap
variable {X : Type} [TopologicalSpace X]
def rationalValueArrow (q : ℚ) : coeff ⟶ coeff :=
  ModuleCat.ofHom (q • (LinearMap.id : coeff →ₗ[ℚ] coeff))
def integerCochainScalarLift (k : ℕ) (φ : Cochain k X) : (awQChains (TopCat.of X)).X k ⟶ coeff :=
  Sigma.desc (fun σ : simplex (TopCat.of X) k => rationalValueArrow (φ (integralSimplexChain k σ) : ℤ))
theorem integerCochainScalarLift_onSimplex (k : ℕ) (φ : Cochain k X) (σ : integralSingularSimplex k X) :
    ((integerCochainScalarLift k φ).hom (unitQ k σ)).down = (φ (integralSimplexChain k σ) : ℤ) := by
  have h : (TopCat.toSSet.obj (TopCat.of X)).ιChainComplex σ ≫ integerCochainScalarLift k φ =
      rationalValueArrow (φ (integralSimplexChain k σ) : ℤ) := by simp [integerCochainScalarLift,SSet.ιChainComplex]
  have he := congrArg ULift.down (ConcreteCategory.congr_hom h (ULift.up (1:ℚ)))
  exact he.trans (by change (φ (integralSimplexChain k σ) : ℚ)*1=_;rw [mul_one])
/-- For the actual original integral cochain and every actual integral chain, the
unnormalized rational AW output equals basis-normalized rationalization of the
original project operator capTwoFour (not merely an abstract cap class). -/
theorem original_integral_cap_commutes (φ : Cochain 2 X) (c : Chain 4 X) :
    (rationalAWChains (TopCat.of X) 2 2 (integerCochainScalarLift 2 φ)).hom (fromIntegerBasis 4 c) =
      fromIntegerBasis 2 (capTwoFour X φ c) := by
  let A := integerCochainScalarLift 2 φ
  let lhs := ((rationalAWChains (TopCat.of X) 2 2 A).hom.toAddMonoidHom).comp (fromIntegerBasis 4)
  let rhs := (fromIntegerBasis 2).comp (capTwoFour X φ).toAddMonoidHom
  have equal : lhs = rhs := integerBasis_ext _ _ (fun σ => by
    change (rationalAWChains (TopCat.of X) 2 2 A).hom (fromIntegerBasis 4 (integralSimplexChain _ σ)) =
      fromIntegerBasis 2 (capTwoFour X φ (integralSimplexChain _ σ))
    rw [actual_integral_generator_cap,awFront_original,awBack_original]
    have cap : capTwoFour X φ (integralSimplexChain 4 σ) =
        φ (integralSimplexChain 2 (faceTwoOfFour false σ)) • integralSimplexChain 2 (faceTwoOfFour true σ) := by
      rw [capTwoFour,←integralSingularChainBasis_apply]
      exact (integralSingularChainBasis 4 X).constr_basis ℕ _ σ
    rw [cap,map_zsmul,fromIntegerBasis_simplex,fromIntegerBasis_simplex]
    rw [show (A.hom (unitQ 2 (faceTwoOfFour false σ))).down = _ from integerCochainScalarLift_onSimplex 2 φ _]
    exact Int.cast_smul_eq_zsmul ℚ _ _)
  exact DFunLike.congr_fun equal c
#print axioms integerCochainScalarLift_onSimplex
#print axioms original_integral_cap_commutes
end KnotHolonomy.ContractRevision20261117.SourceForward0306.DG01.RationalCap
