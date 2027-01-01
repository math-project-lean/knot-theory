import PD081057OpenUnionTargetV2
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set CategoryTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD08Reentry1057

def actualUnionComponentHomeo (Y : TopCat.{0}) (U V W : Set Y) (hW : W ⊆ U ∪ V) :
    ↥((Subtype.val : actualUnionTop Y U V → Y) ⁻¹' W) ≃ₜ ↥W where
  toFun z := ⟨z.val.val,z.property⟩
  invFun z := ⟨⟨z.val,hW z.property⟩,z.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _

def actualUnionLeftIso (Y : TopCat.{0}) (U V : Set Y) :
    TopCat.of ↥(actualUnionLeft Y U V) ≅ TopCat.of ↥U :=
  TopCat.isoOfHomeo (actualUnionComponentHomeo Y U V U subset_union_left)

def actualUnionRightIso (Y : TopCat.{0}) (U V : Set Y) :
    TopCat.of ↥(actualUnionRight Y U V) ≅ TopCat.of ↥V :=
  TopCat.isoOfHomeo (actualUnionComponentHomeo Y U V V subset_union_right)

def actualUnionIntersectionIso (Y : TopCat.{0}) (U V : Set Y) :
    TopCat.of ↥(actualUnionLeft Y U V ∩ actualUnionRight Y U V) ≅ TopCat.of ↥(U ∩ V) :=
  TopCat.isoOfHomeo (actualUnionIntersectionHomeo Y U V)

theorem actual_union_left_square (Y : TopCat.{0}) (U V : Set Y) :
    (actualUnionIntersectionIso Y U V).hom ≫
      TopCat.ofHom (ContinuousMap.inclusion (Set.inter_subset_left (s:=U) (t:=V))) =
    TopCat.ofHom (ContinuousMap.inclusion
      (Set.inter_subset_left (s:=actualUnionLeft Y U V) (t:=actualUnionRight Y U V))) ≫
      (actualUnionLeftIso Y U V).hom := rfl

theorem actual_union_right_square (Y : TopCat.{0}) (U V : Set Y) :
    (actualUnionIntersectionIso Y U V).hom ≫
      TopCat.ofHom (ContinuousMap.inclusion (Set.inter_subset_right (s:=U) (t:=V))) =
    TopCat.ofHom (ContinuousMap.inclusion
      (Set.inter_subset_right (s:=actualUnionLeft Y U V) (t:=actualUnionRight Y U V))) ≫
      (actualUnionRightIso Y U V).hom := rfl
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD08Reentry1057
