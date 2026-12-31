import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Normed.Operator.LinearIsometry
import Mathlib.Algebra.Group.Subgroup.Basic

noncomputable section
open Function
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 500000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002ActualFiniteDeckIdentity

/-- Two groups containing exactly the same actual source and fiber deck
maps are the identical subgroup. Both directions of the published integer
coding are used. Mere existence of some finite frame group is insufficient. -/
theorem same_literal_source_and_fiber_deck_images_are_the_identical_subgroup
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (deck : ℤ → E → E) (fiber : ℤ → F → F)
    (G H : Subgroup ((E ≃ₗᵢ[ℝ] E) × (F ≃ₗᵢ[ℝ] F)))
    (hG : ∀ g : G, ∃ j : ℤ,
      (∀ x : E, g.val.1 x = deck j x) ∧ (∀ a : F, g.val.2 a = fiber j a))
    (hGAll : ∀ j : ℤ, ∃ g : G,
      (∀ x : E, g.val.1 x = deck j x) ∧ (∀ a : F, g.val.2 a = fiber j a))
    (hH : ∀ h : H, ∃ j : ℤ,
      (∀ x : E, h.val.1 x = deck j x) ∧ (∀ a : F, h.val.2 a = fiber j a))
    (hHAll : ∀ j : ℤ, ∃ h : H,
      (∀ x : E, h.val.1 x = deck j x) ∧ (∀ a : F, h.val.2 a = fiber j a)) :
    G = H := by
  have hUnique (g h : (E ≃ₗᵢ[ℝ] E) × (F ≃ₗᵢ[ℝ] F)) (j : ℤ)
      (hgD : ∀ x : E, g.1 x = deck j x) (hgF : ∀ a : F, g.2 a = fiber j a)
      (hhD : ∀ x : E, h.1 x = deck j x) (hhF : ∀ a : F, h.2 a = fiber j a) :
      g = h := by
    apply Prod.ext
    · exact LinearIsometryEquiv.ext (fun x => (hgD x).trans (hhD x).symm)
    · exact LinearIsometryEquiv.ext (fun a => (hgF a).trans (hhF a).symm)
  apply Subgroup.ext
  intro g
  constructor
  · intro hg
    obtain ⟨j,hgD,hgF⟩ := hG ⟨g,hg⟩
    obtain ⟨h,hhD,hhF⟩ := hHAll j
    have hSame : g = h.val := hUnique g h.val j hgD hgF hhD hhF
    rw [hSame]
    exact h.property
  · intro hg
    obtain ⟨j,hgD,hgF⟩ := hH ⟨g,hg⟩
    obtain ⟨h,hhD,hhF⟩ := hGAll j
    have hSame : g = h.val := hUnique g h.val j hgD hgF hhD hhF
    rw [hSame]
    exact h.property

/-- An existing free source action is retained under that literal subgroup
equality. This transports the actual atlas fact to the group already
returned by a native read/return API, without selecting a new action. -/
theorem same_literal_subgroup_retains_the_actual_free_source_action
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (G H : Subgroup ((E ≃ₗᵢ[ℝ] E) × (F ≃ₗᵢ[ℝ] F))) (hSame : G = H)
    (U : Set E)
    (hFree : ∀ x ∈ U, ∀ h : H, h.val.1 x = x → h = 1) :
    ∀ x ∈ U, ∀ g : G, g.val.1 x = x → g = 1 := by
  subst H
  exact hFree

end KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002ActualFiniteDeckIdentity
