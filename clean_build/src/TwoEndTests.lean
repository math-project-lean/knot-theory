import BlockReadTests

/-! Fixed input order for the original two ends. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 1800000
set_option maxRecDepth 9600
set_option linter.unusedSectionVars false
namespace Knot036.Excision

variable {A C : Type*} {N Z : Bool → Type*}
  [AddCommGroup A] [Module ℝ A] [AddCommGroup C] [Module ℝ C]
  [∀ j, AddCommGroup (N j)] [∀ j, Module ℝ (N j)]
  [∀ j, AddCommGroup (Z j)] [∀ j, Module ℝ (Z j)]

theorem tests_at_ends
    (V : (A × (∀ j, N j)) →ₗ[ℝ] (C × (∀ j, Z j)))
    (W : (C × (∀ j, Z j)) → (A × (∀ j, N j)))
    (F : A →ₗ[ℝ] C) (G : (N false × N true) →ₗ[ℝ] C)
    (H₀ : A →ₗ[ℝ] Z false) (H₁ : A →ₗ[ℝ] Z true)
    (K₀ : N false →ₗ[ℝ] Z false) (K₁ : N true →ₗ[ℝ] Z true)
    (B : C → A) (L₀ : C → N false) (L₁ : C → N true)
    (I₀ : Z false → A) (I₁ : Z true → A)
    (J₀ : Z false → N false) (J₁ : Z true → N true)
    (v₁ : ∀ x, (V x).1 = F x.1 + G (x.2 false,x.2 true))
    (v₂ : ∀ x, (V x).2 false = -(H₀ x.1) + K₀ (x.2 false))
    (v₃ : ∀ x, (V x).2 true = -(H₁ x.1) + K₁ (x.2 true))
    (w₁ : ∀ y, (W y).1 = B y.1 - I₀ (y.2 false) - I₁ (y.2 true))
    (w₂ : ∀ y, (W y).2 false = L₀ y.1 + J₀ (y.2 false))
    (w₃ : ∀ y, (W y).2 true = L₁ y.1 + J₁ (y.2 true))
    (z₀ : I₀ 0 = 0) (z₁ : I₁ 0 = 0)
    (n₀ : ∀ z, I₀ (-z) = -(I₀ z)) (n₁ : ∀ z, I₁ (-z) = -(I₁ z))
    (e₀ : J₀ 0 = 0) (e₁ : J₁ 0 = 0)
    (ha : ∀ a, B (F a) + (I₀ (H₀ a) + I₁ (H₁ a)) = a)
    (hn₀ : ∀ l r, L₀ (G (l,r)) + J₀ (K₀ l) = l)
    (hn₁ : ∀ l r, L₁ (G (l,r)) + J₁ (K₁ r) = r)
    (hc : ∀ c, F (B c) + G (L₀ c,L₁ c) = c)
    (hz₀ : ∀ z, H₀ (I₀ z) + K₀ (J₀ z) = z)
    (hz₁ : ∀ z, H₁ (I₁ z) + K₁ (J₁ z) = z)
    (ho₀ : ∀ z, H₀ (I₁ z) = 0) (ho₁ : ∀ z, H₁ (I₀ z) = 0)
    (hx₀ : ∀ c, H₀ (B c) = K₀ (L₀ c)) (hx₁ : ∀ c, H₁ (B c) = K₁ (L₁ c)) :
    ReadTests V W := by
  let H : ∀ j, A →ₗ[ℝ] Z j := Bool.rec (motive := fun j => A →ₗ[ℝ] Z j) H₀ H₁
  let K : ∀ j, N j →ₗ[ℝ] Z j := Bool.rec (motive := fun j => N j →ₗ[ℝ] Z j) K₀ K₁
  let L : ∀ j, C → N j := Bool.rec (motive := fun j => C → N j) L₀ L₁
  let I : ∀ j, Z j → A := Bool.rec (motive := fun j => Z j → A) I₀ I₁
  let J : ∀ j, Z j → N j := Bool.rec (motive := fun j => Z j → N j) J₀ J₁
  refine tests_of_blocks V W F G H K B L I J v₁ ?_ w₁ ?_ ?_ ?_ ?_ ha ?_ hc ?_ ho₀ ho₁ ?_
  · intro x j
    cases j
    · exact v₂ x
    · exact v₃ x
  · intro y j
    cases j
    · exact w₂ y
    · exact w₃ y
  · intro j
    cases j
    · exact z₀
    · exact z₁
  · intro j
    cases j
    · exact n₀
    · exact n₁
  · intro j
    cases j
    · exact e₀
    · exact e₁
  · intro n j
    cases j
    · exact hn₀ _ _
    · exact hn₁ _ _
  · intro j
    cases j
    · exact hz₀
    · exact hz₁
  · intro c j
    cases j
    · exact hx₀ c
    · exact hx₁ c

#print axioms tests_at_ends
end Knot036.Excision
end
