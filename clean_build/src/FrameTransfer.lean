import Surgery

/-! On source and target cores the only necessary compatibility can be
tested separately along a family of local Clifford frames. -/
noncomputable section
namespace Knot036.Excision.Piece
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option maxHeartbeats 1100000
set_option linter.unusedSectionVars false
open Finset

theorem comparable_two {α X Y : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y]
    (f : α → X) (g : α → Y)
    (hf : ∃ c : ℝ, 0 ≤ c ∧ ∀ a, ‖g a‖ ≤ c * ‖f a‖)
    (hg : ∃ c : ℝ, 0 ≤ c ∧ ∀ a, ‖f a‖ ≤ c * ‖g a‖) : comparable f g := by
  obtain ⟨c,hc,hcf⟩ := hf
  obtain ⟨d,hd,hdg⟩ := hg
  refine ⟨max c d,hc.trans (le_max_left _ _),fun a => ⟨?_,?_⟩⟩
  · exact (hcf a).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  · exact (hdg a).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))

theorem inverse_transfer {α β : Type*} (R : α → β) (I : β → α)
    (f : α → ℝ) (g : β → ℝ) (u : α → ℝ) (v : β → ℝ)
    (hf : ∀ z, f z = u z) (hg : ∀ z, g z = v z)
    (h : ∃ c : ℝ, 0 ≤ c ∧ ∀ a, u (I a) ≤ c * v a)
    (hi : ∀ z, I (R z) = z) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ a, f a ≤ c * g (R a) := by
  obtain ⟨c,hc,h⟩ := h
  refine ⟨c,hc,?_⟩
  intro a
  have h₁ := h (R a)
  rw [hi] at h₁
  rw [hf,hg]
  exact h₁

variable {ι κ ι' κ' : Type*}
  [AddCommGroup ι] [Module ℝ ι] [AddCommGroup κ] [Module ℝ κ]
  [AddCommGroup ι'] [Module ℝ ι'] [AddCommGroup κ'] [Module ℝ κ']
  {A : Piece ι κ} {B : Piece ι' κ'} {R : ι →ₗ[ℝ] ι'} {F : κ →ₗ[ℝ] κ'}
  {J : Type*}

theorem symbol_onto (hR : Function.Surjective R)
    (σ : J → ι → κ) (σ' : J → ι' → κ')
    (hi : ∀ j x, F (σ j x) = σ' j (R x))
    (hs : ∀ b, ∃ (s : Finset J) (a : J → ι'), ∑ j ∈ s, σ' j (a j) = b) :
    Function.Surjective F := by
  intro b
  obtain ⟨s,a,ha⟩ := hs b
  choose v hv using fun j => hR (a j)
  refine ⟨∑ j ∈ s, σ j (v j), ?_⟩
  simp only [map_sum,hi,hv,ha]

theorem symbol_lower (hR : comparable (fun a => A.J (A.src a)) (fun a => B.J (B.src (R a))))
    (τ : J → κ → ι) (τ' : J → κ' → ι')
    (hi : ∀ j x, R (τ j x) = τ' j (F x))
    (hf : ∀ x, ∃ s : Finset J,
      ‖A.tgt x‖^2 ≤ ∑ j ∈ s, ‖A.J (A.src (τ j x))‖^2)
    (hg : ∀ x (s : Finset J), (∑ j ∈ s, ‖B.J (B.src (τ' j x))‖^2) ≤ ‖B.tgt x‖^2) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ a, ‖A.tgt a‖ ≤ c * ‖B.tgt (F a)‖ := by
  obtain ⟨c,hc,h⟩ := hR
  refine ⟨c,hc,?_⟩
  intro a
  obtain ⟨s,hs⟩ := hf a
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hc (norm_nonneg _))).mp
  rw [mul_pow]
  refine hs.trans (le_trans ?_ (mul_le_mul_of_nonneg_left (hg (F a) s) (sq_nonneg c)))
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  rw [← hi,← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (h (τ j a)).2 _

theorem dense_of_symbol (B : Piece ι' κ') (hF : Function.Surjective F) :
    DenseRange (B.tgt.comp F) := by
  have hIm : Set.range ⇑B.tgt ⊆ Set.range ⇑(B.tgt.comp F) := by
    rintro _ ⟨b,rfl⟩
    obtain ⟨a,rfl⟩ := hF b
    exact ⟨a,rfl⟩
  exact B.target_dense.mono hIm

#print axioms comparable_two
#print axioms inverse_transfer
#print axioms symbol_onto
#print axioms symbol_lower
#print axioms dense_of_symbol
end Knot036.Excision.Piece
end
