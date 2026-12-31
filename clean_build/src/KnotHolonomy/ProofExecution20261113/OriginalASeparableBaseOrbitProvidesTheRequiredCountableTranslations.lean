import KnotHolonomy.ProofExecution20261113.OriginalCountablyManyRationalRotationsGiveOneRelativeInteriorReturn

noncomputable section
open Filter
open scoped Topology
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 35000000

open KnotHolonomy.ProofExecution20261113.OriginalCountablyManyRationalRotationsGiveOneRelativeInteriorReturn

namespace KnotHolonomy.ProofExecution20261113.OriginalASeparableBaseOrbitProvidesTheRequiredCountableTranslations

universe u

private theorem preservesOrbit
    {X : Type u} [NormedAddCommGroup X] (Ad : (X → X) → Prop)
    (hcomp : ∀ F K, Ad F → Ad K → Ad (F ∘ K))
    (x : X) (F : X ≃ₜ X) (hF : Ad F) (hi : Ad F.symm) :
    Set.MapsTo F {y | ∃ G : X ≃ₜ X, Ad G ∧ Ad G.symm ∧ G x = y}
      {y | ∃ G : X ≃ₜ X, Ad G ∧ Ad G.symm ∧ G x = y} := by
  intro y hy
  obtain ⟨G, hG, hGi, hGy⟩ := hy
  refine ⟨G.trans F, hcomp F G hF hG, hcomp G.symm F.symm hGi hi, ?_⟩
  exact congrArg F hGy

theorem a_separable_base_orbit_provides_the_required_countable_translations :
    ∀ (W X : Type u) [NormedAddCommGroup W] [NormedSpace ℝ W]
      [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
      [SecondCountableTopology X]
      (Ad : (X → X) → Prop) (x : X) (R : ℝ → X ≃ₜ X) (a : W → X → X),
    let O : Set X := {y | ∃ F : X ≃ₜ X, Ad F ∧ Ad F.symm ∧ F x = y}
    IsClosed O → Ad id →
    (∀ F K, Ad F → Ad K → Ad (F ∘ K)) →
    (∀ r s z, R (r + s) z = R r (R s z)) →
    (∀ q : ℚ, Ad (R (q : ℝ)) ∧ Ad (R (q : ℝ)).symm) →
    (∀ D ∈ 𝓝 (0 : W), ∀ᶠ v in 𝓝 (0 : X), ∃ ξ ∈ D,
      ∀ B : X → X, Ad B → B 0 = v → ∀ b : X, ∃ r : ℝ, b = R r (a ξ (B b))) →
    ∀ C : Set X, IsClosed C →
    (∀ᶠ p : W × ℝ in 𝓝 0, R p.2 (a p.1 x) ∈ C) →
    ∃ F : X → X, Ad F ∧ ContinuousAt F x ∧ ∀ᶠ y in 𝓝[O] x, F y ∈ C := by
  intro W X _ _ _ _ _ _ Ad x R a O hO hid hcomp hadd hrat hsplit C hC hsmall
  let O₀ : Set X := {y | ∃ F : X ≃ₜ X, Ad F ∧ Ad F.symm ∧ F 0 = y}
  have hx : x ∈ O := ⟨Homeomorph.refl X, hid, hid, rfl⟩
  have hzero : (0 : X) ∈ O₀ := ⟨Homeomorph.refl X, hid, hid, rfl⟩
  have hchoose : ∀ z : O₀, ∃ F : X ≃ₜ X, Ad F ∧ Ad F.symm ∧ F 0 = z.val :=
    fun z => z.property
  let L : O₀ → X ≃ₜ X := fun z => Classical.choose (hchoose z)
  have hL (z : O₀) : Ad (L z) ∧ Ad (L z).symm ∧ L z 0 = z.val :=
    Classical.choose_spec (hchoose z)
  have htrans : ∀ y ∈ O, ∃ F : X → X,
      Ad F ∧ ContinuousAt F x ∧ F x = y ∧ Set.MapsTo F O O := by
    intro y hy
    obtain ⟨F, hF, hi, hxy⟩ := hy
    exact ⟨F, hF, F.continuous.continuousAt, hxy, preservesOrbit Ad hcomp x F hF hi⟩
  have hrep : ∀ y ∈ O, ∃ F : X ≃ₜ X, F x = y ∧ F 0 ∈ O₀ ∧ Ad F.symm := by
    intro y hy
    obtain ⟨F, hF, hi, hxy⟩ := hy
    exact ⟨F, hxy, ⟨F, hF, hi, rfl⟩, hi⟩
  have hmap : ∀ (z : O₀) (q : ℚ),
      Set.MapsTo ((R (q : ℝ)).symm ∘ (L z).symm) O O := by
    intro z q
    have hleft := preservesOrbit Ad hcomp x (R (q : ℝ)).symm (hrat q).2 (hrat q).1
    have hright := preservesOrbit Ad hcomp x (L z).symm (hL z).2.1 (hL z).1
    exact hleft.comp hright
  exact countably_many_rational_rotations_give_one_relative_interior_return
    W X Ad O x hO hx htrans R a O₀ hzero L (fun z => (hL z).2.2) hadd hrep
    (fun z => ⟨(hL z).1, (hL z).2.1⟩) hsplit C hC hsmall hmap hcomp (fun q => (hrat q).2)

private theorem checkedExpected :
  ∀ (W X : Type u) [NormedAddCommGroup W] [NormedSpace ℝ W]
      [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
      [SecondCountableTopology X]
      (Ad : (X → X) → Prop) (x : X) (R : ℝ → X ≃ₜ X) (a : W → X → X),
    let O : Set X := {y | ∃ F : X ≃ₜ X, Ad F ∧ Ad F.symm ∧ F x = y}
    IsClosed O → Ad id →
    (∀ F K, Ad F → Ad K → Ad (F ∘ K)) →
    (∀ r s z, R (r + s) z = R r (R s z)) →
    (∀ q : ℚ, Ad (R (q : ℝ)) ∧ Ad (R (q : ℝ)).symm) →
    (∀ D ∈ 𝓝 (0 : W), ∀ᶠ v in 𝓝 (0 : X), ∃ ξ ∈ D,
      ∀ B : X → X, Ad B → B 0 = v → ∀ b : X, ∃ r : ℝ, b = R r (a ξ (B b))) →
    ∀ C : Set X, IsClosed C →
    (∀ᶠ p : W × ℝ in 𝓝 0, R p.2 (a p.1 x) ∈ C) →
    ∃ F : X → X, Ad F ∧ ContinuousAt F x ∧ ∀ᶠ y in 𝓝[O] x, F y ∈ C := a_separable_base_orbit_provides_the_required_countable_translations.{u}

end KnotHolonomy.ProofExecution20261113.OriginalASeparableBaseOrbitProvidesTheRequiredCountableTranslations
