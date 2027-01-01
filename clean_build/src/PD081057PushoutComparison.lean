import PD081057OpenUnionTargetV2
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
open CategoryTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD08Reentry1057
universe u v
variable {C : Type u} [Category.{v} C]
variable {Z X Y P Q : C} {f : Z ⟶ X} {g : Z ⟶ Y}
variable {i : X ⟶ P} {j : Y ⟶ P} {i' : X ⟶ Q} {j' : Y ⟶ Q}

def actualPushoutIso (hP : IsPushout f g i j) (hQ : IsPushout f g i' j') : P ≅ Q where
  hom := hP.desc i' j' hQ.w
  inv := hQ.desc i j hP.w
  hom_inv_id := by
    apply hP.hom_ext
    · rw [←Category.assoc,hP.inl_desc,hQ.inl_desc,Category.comp_id]
    · rw [←Category.assoc,hP.inr_desc,hQ.inr_desc,Category.comp_id]
  inv_hom_id := by
    apply hQ.hom_ext
    · rw [←Category.assoc,hQ.inl_desc,hP.inl_desc,Category.comp_id]
    · rw [←Category.assoc,hQ.inr_desc,hP.inr_desc,Category.comp_id]

theorem actualPushoutIso_left (hP : IsPushout f g i j) (hQ : IsPushout f g i' j') :
    i ≫ (actualPushoutIso hP hQ).hom = i' := hP.inl_desc _ _ _

theorem actualPushoutIso_right (hP : IsPushout f g i j) (hQ : IsPushout f g i' j') :
    j ≫ (actualPushoutIso hP hQ).hom = j' := hP.inr_desc _ _ _
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD08Reentry1057
