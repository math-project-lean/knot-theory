import CT05ActualOpenRelativeSmall
noncomputable section
open CategoryTheory AlgebraicTopology
namespace CT05RelativeSupport

variable {X : TopCat.{0}} {ι : Type} (U : ι → Set X)
abbrev Z := ModuleCat.of ℤ (ULift.{0} ℤ)

theorem smallSubdivisionHomotopy_fixed_generator {i : ℕ}
    (σ : (TopCat.toSSet.obj X).obj (Opposite.op (SimplexCategory.mk i))) (j : ℕ)
    (hσ : σ ∈ (X.smallSingularSubcomplex U).obj (Opposite.op (SimplexCategory.mk i))) :
    (TopCat.toSSet.obj X).ιChainComplex σ ≫ TauCeti.singularSmallApproxHom Z U i j = 0 := by
  rw [TauCeti.ιChainComplex_singularSmallApproxHom,
    TauCeti.singularSubdivisionDepth_eq_zero Z U i σ hσ]
  rfl

theorem smallSubdivisionHomotopy_annihilates_small (i j : ℕ) :
    (SSet.chainComplexMap (X.smallSingularSubcomplex U).ι Z).f i ≫
      TauCeti.singularSmallApproxHom Z U i j = 0 := by
  apply SSet.chainComplex_hom_ext
  intro σ
  rw [← Category.assoc, SSet.ι_chainComplexMap_f, Limits.comp_zero]
  exact smallSubdivisionHomotopy_fixed_generator U σ.val j σ.property

#print axioms smallSubdivisionHomotopy_fixed_generator
#print axioms smallSubdivisionHomotopy_annihilates_small
end CT05RelativeSupport
