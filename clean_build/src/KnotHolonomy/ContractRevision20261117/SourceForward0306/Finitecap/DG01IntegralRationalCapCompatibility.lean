import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.DG01CurrentIntegralBasisReadback
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory DifferentialGeometry.Topology
open KnotHolonomy.FullContracts20261013.ExceptionalPairing
open scoped Simplicial
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.DG01.RationalCap
variable {X : Type} [TopologicalSpace X]

theorem unitQ_boundary (k : ℕ) (σ : integralSingularSimplex (k+1) X) :
    ((awQChains (TopCat.of X)).d (k+1) k).hom (unitQ (k+1) σ) =
      ∑ i : Fin (k+2), ((-1 : ℤ)^i.val) • unitQ k (((TopCat.toSSet.obj (TopCat.of X)).δ i) σ) := by
  let S := TopCat.toSSet.obj (TopCat.of X)
  have h := S.ιChainComplex_d (R := coeff) σ
  let ev : (coeff ⟶ (awQChains (TopCat.of X)).X k) →+ (awQChains (TopCat.of X)).X k :=
    { toFun := fun f => f.hom (ULift.up (1:ℚ)), map_zero' := rfl, map_add' := fun _ _ => rfl }
  calc
    _ = ev (S.ιChainComplex σ ≫ (S.chainComplex coeff).d (k+1) k) := rfl
    _ = ev (∑ i : Fin (k+2), ((-1:ℤ)^i.val) • S.ιChainComplex ((S.δ i) σ)) := congrArg ev h
    _ = _ := by
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro i hi
      rw [map_zsmul]
      rfl

theorem fromIntegerBasis_boundary (k : ℕ) (c : Chain (k+1) X) :
    ((awQChains (TopCat.of X)).d (k+1) k).hom (fromIntegerBasis (k+1) c) =
      fromIntegerBasis k (((integralSingularChains X).d (k+1) k).hom c) := by
  let lhs := (((awQChains (TopCat.of X)).d (k+1) k).hom.toAddMonoidHom).comp (fromIntegerBasis (k+1))
  let rhs := (fromIntegerBasis k).comp (((integralSingularChains X).d (k+1) k).hom.toAddMonoidHom)
  have he : lhs = rhs := integerBasis_ext _ _ (fun σ => by
    change ((awQChains _).d (k+1) k).hom (fromIntegerBasis (k+1) (integralSimplexChain _ σ)) =
      fromIntegerBasis k (((integralSingularChains X).d _ _).hom (integralSimplexChain _ σ))
    rw [fromIntegerBasis_simplex,unitQ_boundary,integralSimplexChain_boundary,map_sum]
    apply Finset.sum_congr rfl; intro i hi; rw [map_zsmul,fromIntegerBasis_simplex])
  exact DFunLike.congr_fun he c

/-- The project's own rational AW cap on the image of the original literal integral
simplex evaluates its first face and scales its last integral face generator. -/
theorem actual_integral_generator_cap (A : (awQChains (TopCat.of X)).X 2 ⟶ coeff)
    (σ : integralSingularSimplex 4 X) :
    (rationalAWChains (TopCat.of X) 2 2 A).hom (fromIntegerBasis 4 (integralSimplexChain _ σ)) =
      (A.hom (fromIntegerBasis 2 (integralSimplexChain 2 (awFaces (TopCat.of X) 2 2 σ).1))).down •
        fromIntegerBasis 2 (integralSimplexChain 2 (awFaces (TopCat.of X) 2 2 σ).2) := by
  rw [fromIntegerBasis_simplex,fromIntegerBasis_simplex,fromIntegerBasis_simplex]
  have h := ConcreteCategory.congr_hom (rationalAWChains_onSimplex (TopCat.of X) 2 2 A σ) (ULift.up (1:ℚ))
  let u := (awFaces (TopCat.of X) 2 2 σ).1
  let v := (awFaces (TopCat.of X) 2 2 σ).2
  let q := A.hom (unitQ 2 u)
  let F : coeff ⟶ (awQChains (TopCat.of X)).X 2 := (TopCat.toSSet.obj (TopCat.of X)).ιChainComplex v
  have hq : q = q.down • (ULift.up (1:ℚ) : coeff) := by apply ULift.ext; simp [q]
  exact h.trans (by change F.hom q = q.down • F.hom (ULift.up 1); conv_lhs => rw [hq]; exact map_smul F.hom _ _)

#print axioms fromIntegerBasis_boundary
#print axioms actual_integral_generator_cap
end KnotHolonomy.ContractRevision20261117.SourceForward0306.DG01.RationalCap
