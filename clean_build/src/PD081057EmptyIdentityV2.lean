import PD081057EmptyComparisonChainV6
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set CategoryTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD08Reentry1057
open DG01 DG01.RationalCap PD03Reentry1024


theorem original_functor_transport {C D : Type*} [Category C] [Category D]
    (F : C ⥤ D) {X Y : C} (h : X = Y) :
    F.map (eqToHom h) = eqToHom (congrArg F.obj h) := by
  cases h
  exact F.map_id X

theorem subset_identity_eqToHom (Y : TopCat.{0}) (A B : Set Y) (h : A = B)
    (hm : MapsTo (𝟙 Y) A B) :
    TopPair.ofSubsetMap (𝟙 Y) hm = eqToHom (congrArg (fun C => TopPair.ofSubset (X:=Y) C) h) := by
  subst B
  ext x <;> rfl

theorem original_empty_pair_transport (Y : TopCat.{0}) (A : Set Y) :
    TopPair.toSSetPair.map
      (TopPair.ofSubsetMap (𝟙 Y) (show MapsTo (𝟙 Y) (A ∪ ∅) A from by
        intro x hx; change x ∈ A; simpa only [union_empty] using hx)) =
      eqToHom (original_union_empty_pair Y A) := by
  rw [subset_identity_eqToHom Y (A ∪ ∅) A (union_empty A)]
  exact original_functor_transport TopPair.toSSetPair _

theorem original_empty_comparison_transport (Y : TopCat.{0}) (A : Set Y) :
    originalEmptyComparisonV6 Y A =
      SSetPair.chainComplexMap (publicUnionComparison Y A ∅) coeff ≫
        eqToHom (congrArg (fun P : SSetPair.{0} => P.chainComplex coeff) (original_union_empty_pair Y A)) := by
  unfold originalEmptyComparisonV6 originalEmptyPairMapV6
  rw [original_empty_pair_transport]
  change ((SSetPair.chainComplexFunctor (ModuleCat.{0} ℚ)).obj coeff).map (_ ≫ _) = _
  rw [Functor.map_comp]
  exact congrArg (fun f => SSetPair.chainComplexMap (publicUnionComparison Y A ∅) coeff ≫ f)
    (original_functor_transport ((SSetPair.chainComplexFunctor (ModuleCat.{0} ℚ)).obj coeff) _)

theorem original_empty_homology_transport (Y : TopCat.{0}) (A : Set Y) (k : ℕ) :
    HomologicalComplex.homologyMap (originalEmptyComparisonV6 Y A) k =
      HomologicalComplex.homologyMap (SSetPair.chainComplexMap (publicUnionComparison Y A ∅) coeff) k ≫
        (originalUnionEmptyIso Y A k).hom := by
  rw [original_empty_comparison_transport, HomologicalComplex.homologyMap_comp]
  exact congrArg (fun f => HomologicalComplex.homologyMap
    (SSetPair.chainComplexMap (publicUnionComparison Y A ∅) coeff) k ≫ f)
    (original_functor_transport (HomologicalComplex.homologyFunctor _ _ k) _)
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD08Reentry1057
