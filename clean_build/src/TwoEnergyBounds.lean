import Mathlib.Analysis.SpecialFunctions.Pow.Real
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
namespace P038.TwoEnergyBounds
variable {X : Type*} (e₀ e₁ p₀ p₁ : X → ℝ)

theorem add_two (he₀ : ∀ s, 0 ≤ e₀ s) (he₁ : ∀ s, 0 ≤ e₁ s)
    (h₀ : ∃ F G : ℝ, 0 < F ∧ 0 < G ∧ ∀ s, e₀ s ≤ F*p₀ s ∧ p₀ s ≤ G*e₀ s)
    (h₁ : ∃ F G : ℝ, 0 < F ∧ 0 < G ∧ ∀ s, e₁ s ≤ F*p₁ s ∧ p₁ s ≤ G*e₁ s) :
    ∃ F G : ℝ, 0 < F ∧ 0 < G ∧ ∀ s,
      e₀ s + e₁ s ≤ F * (p₀ s + p₁ s) ∧ p₀ s + p₁ s ≤ G * (e₀ s + e₁ s) := by
  obtain ⟨F₀,G₀,hF₀,hG₀,h₀⟩ := h₀
  obtain ⟨F₁,G₁,hF₁,hG₁,h₁⟩ := h₁
  refine ⟨F₀+F₁,G₀+G₁,add_pos hF₀ hF₁,add_pos hG₀ hG₁,?_⟩
  intro s
  have hp₀ : 0 ≤ p₀ s := by nlinarith [he₀ s,(h₀ s).1]
  have hp₁ : 0 ≤ p₁ s := by nlinarith [he₁ s,(h₁ s).1]
  constructor
  · nlinarith [(h₀ s).1,(h₁ s).1,mul_nonneg hF₀.le hp₁,mul_nonneg hF₁.le hp₀]
  · nlinarith [(h₀ s).2,(h₁ s).2,mul_nonneg hG₀.le (he₁ s),mul_nonneg hG₁.le (he₀ s)]

end P038.TwoEnergyBounds
