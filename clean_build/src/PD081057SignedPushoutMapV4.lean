import PD081057UnionSmallIso
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
open CategoryTheory CategoryTheory.Limits
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD08Reentry1057
open DG08.CurrentMVShortExact
universe u v
variable {C : Type u} [Category.{v} C] [Abelian C]
variable {A B D T A' B' D' T' : C}
variable {a : A ⟶ B} {b : A ⟶ D} {i : B ⟶ T} {j : D ⟶ T}
variable {a' : A' ⟶ B'} {b' : A' ⟶ D'} {i' : B' ⟶ T'} {j' : D' ⟶ T'}

def actualSignedPushoutMap (S : CommSq a b i j) (S' : CommSq a' b' i' j')
    (x : A ⟶ A') (y : B ⟶ B') (z : D ⟶ D') (w : T ⟶ T')
    (h₁ : a ≫ y = x ≫ a') (h₂ : b ≫ z = x ≫ b')
    (h₃ : i ≫ w = y ≫ i') (h₄ : j ≫ w = z ≫ j') :
    signedPushoutComplex S ⟶ signedPushoutComplex S' :=
  ShortComplex.homMk x (biprod.map y z) w
    (by
      symm
      change biprod.lift a (-b) ≫ biprod.map y z = x ≫ biprod.lift a' (-b')
      apply biprod.hom_ext <;> simp [Category.assoc,h₁,h₂])
    (by
      symm
      change biprod.desc i j ≫ w = biprod.map y z ≫ biprod.desc i' j'
      apply biprod.hom_ext' <;> simp [h₃,h₄])
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD08Reentry1057
