import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.CategoryTheory.SingleObj
import Mathlib.CategoryTheory.Category.ULift

/-!
Actual whisker transport from a groupoid to the one-object category of a group.
End multiplication is reverse composition, matching SingleObj's convention.
-/

set_option backward.isDefEq.respectTransparency false

open CategoryTheory

universe u v w u' v'

namespace KnotHolonomy.Topology.BasedGroupoidTransport

noncomputable section

variable {C : Type u} [Groupoid.{v} C]

/-- Send an arrow to the based loop obtained by actual chosen whiskers. -/
def whiskerFunctor (b : C) (c : ∀ x : C, b ⟶ x) : C ⥤ SingleObj (End b) where
  obj _ := SingleObj.star (End b)
  map {x y} a := (show b ⟶ b from c x ≫ a ≫ (CategoryTheory.inv (C := C) (c y)))
  map_id x := by
    change c x ≫ 𝟙 x ≫ inv (c x) = 𝟙 b
    simp
  map_comp {x y z} a d := by
    change c x ≫ (a ≫ d) ≫ inv (c z) =
      (c x ≫ a ≫ inv (c y)) ≫ (c y ≫ d ≫ inv (c z))
    simp [Category.assoc]

variable {G : Type w} [Group G]

/-- Extend a based group homomorphism using explicit whiskers. -/
def transportFunctor (b : C) (c : ∀ x : C, b ⟶ x) (h : End b →* G) :
    C ⥤ SingleObj G :=
  whiskerFunctor b c ⋙ SingleObj.mapHom (End b) G h

/-- A functor to SingleObj G induces an actual based group homomorphism. -/
def basedHom (F : C ⥤ SingleObj G) (b : C) : End b →* G where
  toFun a := F.map a
  map_one' := F.map_id b
  map_mul' a d := F.map_comp d a

@[simp] theorem basedHom_apply (F : C ⥤ SingleObj G) (b : C) (a : End b) :
    basedHom F b a = F.map a := rfl

@[simp] theorem basedHom_transport (b : C) (c : ∀ x : C, b ⟶ x)
    (hc : c b = 𝟙 b) (h : End b →* G) :
    basedHom (transportFunctor b c h) b = h := by
  ext a
  change h (c b ≫ a ≫ inv (c b)) = h a
  simp [hc]

variable {D : Type u'} [Groupoid.{v'} D]

/-- Coherent whiskers make transport commute strictly with a real functor. -/
theorem transport_naturality (F : C ⥤ D) (b : C)
    (c : ∀ x : C, b ⟶ x) (d : ∀ y : D, F.obj b ⟶ y)
    (hcd : ∀ x, d (F.obj x) = F.map (c x)) (h : End (F.obj b) →* G) :
    F ⋙ transportFunctor (F.obj b) d h =
      transportFunctor b c (h.comp (F.mapEnd b)) := by
  apply Functor.hext (F := F ⋙ transportFunctor (F.obj b) d h)
    (G := transportFunctor b c (h.comp (F.mapEnd b))) (fun _ => rfl)
  intro x y a
  apply heq_of_eq
  change h (d (F.obj x) ≫ F.map a ≫ inv (d (F.obj y))) =
    h (F.map (c x ≫ a ≫ inv (c y)))
  rw [hcd x, hcd y]
  simp only [Functor.map_comp, Functor.map_inv]

@[simp] theorem basedHom_comp (F : C ⥤ D) (H : D ⥤ SingleObj G) (b : C) :
    basedHom (F ⋙ H) b = (basedHom H (F.obj b)).comp (F.mapEnd b) := rfl

end

end KnotHolonomy.Topology.BasedGroupoidTransport


