import PD081057UnionSmallIso
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set CategoryTheory TopCat
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD08Reentry1057
open DG08.CurrentSphereMVPushout PD03Reentry1024

def actualUnionSmallToUnion (Y : TopCat.{0}) (U V : Set Y) :
    actualUnionAmbientSmall Y U V ⟶ toSSet.obj (actualUnionTop Y U V) :=
  (actualUnionSmallIso Y U V).hom ≫
    ((actualUnionTop Y U V).smallSingularSubcomplex
      ![actualUnionLeft Y U V,actualUnionRight Y U V]).ι

theorem actual_union_small_forget (Y : TopCat.{0}) (U V : Set Y) :
    actualUnionSmallToUnion Y U V ≫ toSSet.map (ofHom (ContinuousMap.subtypeVal (U ∪ V))) =
      (Y.smallSingularSubcomplex ![U,V]).ι := by
  apply (currentSmallCoverPushout U V).hom_ext
  · change leftDenominator Y U V ≫ _ = leftDenominator Y U V ≫ _
    unfold actualUnionSmallToUnion
    simp only [←Category.assoc]
    rw [actual_union_small_left]
    simp only [actualUnionNestedLeft,leftDenominator,Category.assoc,toSmallSingularSubcomplex_ι]
    rw [←Functor.map_comp,←Functor.map_comp]
    rfl
  · change rightDenominator Y U V ≫ _ = rightDenominator Y U V ≫ _
    unfold actualUnionSmallToUnion
    simp only [←Category.assoc]
    rw [actual_union_small_right]
    simp only [actualUnionNestedRight,rightDenominator,Category.assoc,toSmallSingularSubcomplex_ι]
    rw [←Functor.map_comp,←Functor.map_comp]
    rfl
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD08Reentry1057
