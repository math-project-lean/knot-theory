import PD071056OppositeRowTransportV2
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Biproducts
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
open CategoryTheory CategoryTheory.Limits
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD07Reentry1056
variable {C D : Type*} [Category C] [Category D] [Preadditive C] [Preadditive D]
    (F : Cᵒᵖ ⥤ D) [F.Additive] (X Y : C) [HasBinaryBiproduct X Y]
    [PreservesBinaryBiproduct (Opposite.op X) (Opposite.op Y) F]

def oppositeBiprodIso : F.obj (Opposite.op (X ⊞ Y)) ≅ F.obj (Opposite.op X) ⊞ F.obj (Opposite.op Y) :=
  F.mapIso (biprod.opIso X Y) ≪≫ F.mapBiprod (Opposite.op X) (Opposite.op Y)

theorem oppositeBiprod_desc {Z : C} (f : X ⟶ Z) (g : Y ⟶ Z) :
    F.map (biprod.desc f g).op ≫ (oppositeBiprodIso F X Y).hom =
      biprod.lift (F.map f.op) (F.map g.op) := by
  have h : (biprod.desc f g).op ≫ (biprod.opIso X Y).hom = biprod.lift f.op g.op := by
    apply biprod.hom_ext
    · simp [Category.assoc]
      exact congrArg (fun f => f.op) (biprod.inl_desc f g)
    · simp [Category.assoc]
      exact congrArg (fun f => f.op) (biprod.inr_desc f g)
  change F.map (biprod.desc f g).op ≫
    (F.map (biprod.opIso X Y).hom ≫ (F.mapBiprod (Opposite.op X) (Opposite.op Y)).hom) = _
  rw [← Category.assoc, ← F.map_comp,h]
  exact biprod.map_lift_mapBiprod F _ _ _ _

theorem oppositeBiprod_lift {Z : C} (f : Z ⟶ X) (g : Z ⟶ Y) :
    (oppositeBiprodIso F X Y).inv ≫ F.map (biprod.lift f g).op =
      biprod.desc (F.map f.op) (F.map g.op) := by
  have h : (biprod.opIso X Y).inv ≫ (biprod.lift f g).op = biprod.desc f.op g.op := by
    apply biprod.hom_ext'
    · simp [← Category.assoc]
      exact congrArg (fun f => f.op) (biprod.lift_fst f g)
    · simp [← Category.assoc]
      exact congrArg (fun f => f.op) (biprod.lift_snd f g)
  change ((F.mapBiprod (Opposite.op X) (Opposite.op Y)).inv ≫ F.map (biprod.opIso X Y).inv) ≫
    F.map (biprod.lift f g).op = _
  rw [Category.assoc, ← F.map_comp,h]
  exact biprod.mapBiprod_inv_map_desc F _ _ _ _
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD07Reentry1056
