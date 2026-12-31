import Mathlib.GroupTheory.FreeGroup.IsFreeGroup

/-! Algebraic conversion of a proved generator universal property to an explicit
free-group equivalence. Every topology caller must first prove the homomorphism
universal property from its actual space, actual inclusion maps, and van Kampen.
This file supplies no topology hypotheses or presentation-certificate structure. -/

noncomputable section
open Function

namespace KnotHolonomy.Topology.FiniteGeneratorUniversal

universe u v
variable {A : Type u} [Group A] (ι : Type u) (generator : ι → A)
variable (universal : ∀ (H : Type u) [Group H] (g : ι → H),
  ∃! f : A →* H, ∀ i, f (generator i) = g i)

/-- The actual proved universal property determines a concrete free-group equivalence. -/
def equivOfUniversal : A ≃* FreeGroup ι :=
  (FreeGroupBasis.ofUniqueLift ι generator (fun {H} _ g => universal H g)).repr

/-- The inverse is exactly the standard free-group lift of the specified generators. -/
theorem equivOfUniversal_symm_apply (w : FreeGroup ι) :
    (equivOfUniversal ι generator universal).symm w = FreeGroup.lift generator w := rfl

/-- Exact forward generator normalization; no basis sign or order is left implicit. -/
@[simp] theorem equivOfUniversal_generator (i : ι) :
    equivOfUniversal ι generator universal (generator i) = FreeGroup.of i := by
  apply (equivOfUniversal ι generator universal).symm.injective
  rw [MulEquiv.symm_apply_apply, equivOfUniversal_symm_apply, FreeGroup.lift_apply_of]

include universal

/-- The established equivalence extends the proved small-universe universal
property to arbitrary target-group universes. -/
theorem universalAnyUniverse (H : Type v) [Group H] (g : ι → H) :
    ∃! f : A →* H, ∀ i, f (generator i) = g i := by
  let e := equivOfUniversal ι generator universal
  let f := (FreeGroup.lift g).comp e.toMonoidHom
  have hf : ∀ i, f (generator i) = g i := by
    intro i
    change FreeGroup.lift g (e (generator i)) = g i
    rw [equivOfUniversal_generator]
    exact FreeGroup.lift_apply_of
  refine ⟨f, hf, ?_⟩
  intro k hk
  have he : k.comp e.symm.toMonoidHom = FreeGroup.lift g := by
    apply FreeGroup.ext_hom
    intro i
    change k (e.symm (FreeGroup.of i)) = FreeGroup.lift g (FreeGroup.of i)
    rw [equivOfUniversal_symm_apply, FreeGroup.lift_apply_of, FreeGroup.lift_apply_of]
    exact hk i
  apply MonoidHom.ext
  intro p
  have hp := congrArg (fun h => h (e p)) he
  change k (e.symm (e p)) = FreeGroup.lift g (e p) at hp
  change k p = FreeGroup.lift g (e p)
  simpa only [MulEquiv.symm_apply_apply] using hp

end KnotHolonomy.Topology.FiniteGeneratorUniversal


