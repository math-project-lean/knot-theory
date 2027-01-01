import PD081057UnionComponentHomeos
import PD081057PushoutComparison
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set CategoryTheory TopCat
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD08Reentry1057
open DG08.CurrentSphereMVPushout PD03Reentry1024

abbrev actualUnionAmbientSmall (Y : TopCat.{0}) (U V : Set Y) :=
  (Y.smallSingularSubcomplex ![U,V]).toSSet
abbrev actualUnionNestedSmall (Y : TopCat.{0}) (U V : Set Y) :=
  ((actualUnionTop Y U V).smallSingularSubcomplex
    ![actualUnionLeft Y U V,actualUnionRight Y U V]).toSSet

def actualUnionNestedLeft (Y : TopCat.{0}) (U V : Set Y) :
    toSSet.obj (TopCat.of ↥U) ⟶ actualUnionNestedSmall Y U V :=
  toSSet.map (actualUnionLeftIso Y U V).inv ≫
    toSmallSingularSubcomplex ![actualUnionLeft Y U V,actualUnionRight Y U V]
      (Matrix.cons_val_zero (actualUnionLeft Y U V) ![actualUnionRight Y U V]).superset

def actualUnionNestedRight (Y : TopCat.{0}) (U V : Set Y) :
    toSSet.obj (TopCat.of ↥V) ⟶ actualUnionNestedSmall Y U V :=
  toSSet.map (actualUnionRightIso Y U V).inv ≫
    toSmallSingularSubcomplex ![actualUnionLeft Y U V,actualUnionRight Y U V]
      ((Matrix.cons_val_one (actualUnionLeft Y U V) ![actualUnionRight Y U V]).trans
        (Matrix.cons_val_zero (actualUnionRight Y U V) ![])).superset

theorem actual_union_nested_pushout (Y : TopCat.{0}) (U V : Set Y) :
    IsPushout
      (toSSet.map (ofHom (ContinuousMap.inclusion (Set.inter_subset_left (s:=U) (t:=V)))))
      (toSSet.map (ofHom (ContinuousMap.inclusion (Set.inter_subset_right (s:=U) (t:=V)))))
      (actualUnionNestedLeft Y U V) (actualUnionNestedRight Y U V) := by
  refine (currentSmallCoverPushout (actualUnionLeft Y U V) (actualUnionRight Y U V)).of_iso'
    (toSSet.mapIso (actualUnionIntersectionIso Y U V).symm)
    (toSSet.mapIso (actualUnionLeftIso Y U V).symm)
    (toSSet.mapIso (actualUnionRightIso Y U V).symm) (Iso.refl _) ?_ ?_ ?_ ?_
  · change toSSet.map _ ≫ toSSet.map _ = toSSet.map _ ≫ toSSet.map _
    rw [←Functor.map_comp,←Functor.map_comp]
    rfl
  · change toSSet.map _ ≫ toSSet.map _ = toSSet.map _ ≫ toSSet.map _
    rw [←Functor.map_comp,←Functor.map_comp]
    rfl
  · exact (Category.comp_id _).symm
  · exact (Category.comp_id _).symm

/-- Actual simplicial isomorphism between ambient small chains and the same
cover inside the union. No map from the full ambient Y into U∪V is used. -/
def actualUnionSmallIso (Y : TopCat.{0}) (U V : Set Y) :
    actualUnionAmbientSmall Y U V ≅ actualUnionNestedSmall Y U V :=
  actualPushoutIso (currentSmallCoverPushout U V) (actual_union_nested_pushout Y U V)

theorem actual_union_small_left (Y : TopCat.{0}) (U V : Set Y) :
    leftDenominator Y U V ≫ (actualUnionSmallIso Y U V).hom = actualUnionNestedLeft Y U V :=
  actualPushoutIso_left _ _

theorem actual_union_small_right (Y : TopCat.{0}) (U V : Set Y) :
    rightDenominator Y U V ≫ (actualUnionSmallIso Y U V).hom = actualUnionNestedRight Y U V :=
  actualPushoutIso_right _ _
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD08Reentry1057
