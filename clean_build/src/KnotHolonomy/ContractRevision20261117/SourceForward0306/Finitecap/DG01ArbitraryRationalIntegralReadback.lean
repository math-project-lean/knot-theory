import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.DG01ActualIntegralCapReadback
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory CategoryTheory.Limits DifferentialGeometry.Topology
open KnotHolonomy.FullContracts20261013.ExceptionalPairing
open scoped Simplicial
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.DG01.RationalCap
variable {X : Type} [TopologicalSpace X]

def rationalCochainOnIntegral (k : ℕ) (φ : Chain k X →+ ULift.{0} ℚ) : (awQChains (TopCat.of X)).X k ⟶ coeff :=
  Sigma.desc (fun σ : simplex (TopCat.of X) k => rationalValueArrow (φ (integralSimplexChain k σ)).down)

theorem rationalCochainOnIntegral_unit (k : ℕ) (φ : Chain k X →+ ULift.{0} ℚ) (σ : integralSingularSimplex k X) :
    (rationalCochainOnIntegral k φ).hom (unitQ k σ) = φ (integralSimplexChain k σ) := by
  have h : (TopCat.toSSet.obj (TopCat.of X)).ιChainComplex σ ≫ rationalCochainOnIntegral k φ =
      rationalValueArrow (φ (integralSimplexChain k σ)).down := by simp [rationalCochainOnIntegral,SSet.ιChainComplex]
  apply (ConcreteCategory.congr_hom h (ULift.up (1:ℚ))).trans
  apply ULift.ext
  change _ * 1 = _
  rw [mul_one]

theorem rationalCochainOnIntegral_readback (k : ℕ) (φ : Chain k X →+ ULift.{0} ℚ) (c : Chain k X) :
    (rationalCochainOnIntegral k φ).hom (fromIntegerBasis k c) = φ c := by
  let L := (rationalCochainOnIntegral k φ).hom.toAddMonoidHom.comp (fromIntegerBasis k)
  have e : L = φ := integerBasis_ext _ _ (fun σ => by
    change (rationalCochainOnIntegral k φ).hom (fromIntegerBasis k (integralSimplexChain k σ)) = _
    rw [fromIntegerBasis_simplex,rationalCochainOnIntegral_unit])
  exact DFunLike.congr_fun e c

/-- Equality on ALL integral 4-chains for the exact retained integral-face formula with
ANY additive rational-valued degree-two cochain, not merely integral-valued cochains. -/
theorem original_rational_front_back (φ : Chain 2 X →+ ULift.{0} ℚ) (c : Chain 4 X) :
    (rationalAWChains (TopCat.of X) 2 2 (rationalCochainOnIntegral 2 φ)).hom (fromIntegerBasis 4 c) =
      ((integralSingularChainBasis 4 X).constr ℕ (fun σ =>
        (φ (integralSimplexChain 2 (faceTwoOfFour false σ))).down •
        fromIntegerBasis 2 (integralSimplexChain 2 (faceTwoOfFour true σ)))) c := by
  let A := rationalCochainOnIntegral 2 φ
  let L := (rationalAWChains (TopCat.of X) 2 2 A).hom.toAddMonoidHom.comp (fromIntegerBasis 4)
  let T := ((integralSingularChainBasis 4 X).constr ℕ (fun σ =>
        (φ (integralSimplexChain 2 (faceTwoOfFour false σ))).down •
        fromIntegerBasis 2 (integralSimplexChain 2 (faceTwoOfFour true σ)))).toAddMonoidHom
  have e : L = T := integerBasis_ext _ _ (fun σ => by
    change (rationalAWChains (TopCat.of X) 2 2 A).hom (fromIntegerBasis 4 (integralSimplexChain 4 σ)) = _
    rw [actual_integral_generator_cap,awFront_original,awBack_original]
    have a := rationalCochainOnIntegral_readback 2 φ (integralSimplexChain 2 (faceTwoOfFour false σ))
    rw [show A.hom (fromIntegerBasis 2 (integralSimplexChain 2 (faceTwoOfFour false σ))) = _ from a]
    symm
    exact (by dsimp only [T,LinearMap.toAddMonoidHom_coe]; rw [←integralSingularChainBasis_apply (n := 4)];exact Module.Basis.constr_basis _ ℕ _ _))
  exact DFunLike.congr_fun e c
#print axioms rationalCochainOnIntegral_readback
#print axioms original_rational_front_back
end KnotHolonomy.ContractRevision20261117.SourceForward0306.DG01.RationalCap
