import P053InverseFrameDiagram

/-! Exact input and dependent fibre readbacks for an unchanged frame.
Only ordinary equivalence laws are used; the actual original maps are
supplied by their already checked value equations. -/
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
namespace P053.EquivInputReadback
universe u v w r

theorem inverse_input {A : Type u} {B : Type v} {C : Type w}
    (I : A ≃ B) (f : B → C) (g : A → C)
    (h : ∀ a, f (I a) = g a) (b : B) : f b = g (I.symm b) :=
  (congrArg f (I.apply_symm_apply b)).symm.trans (h (I.symm b))

theorem value_heq_of_coordinates {P : Type u} {F : P → Type v} {W : Type w}
    (J : ∀ p, W ≃ F p) {p q : P} (hp : p = q)
    (v : F p) (w : F q) (h : (J p).symm v = (J q).symm w) : HEq v w := by
  cases hp
  exact heq_of_eq ((J p).symm.injective h)

#print axioms inverse_input
#print axioms value_heq_of_coordinates
end P053.EquivInputReadback
