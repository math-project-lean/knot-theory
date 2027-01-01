import TriangularReverse

/-! Each end only sees its own auxiliary cap. Zero and negative readings are sufficient. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 1550000
set_option maxRecDepth 9600
set_option linter.unusedSectionVars false
namespace Knot036.Excision

variable {A C : Type*} {N Z : Bool → Type*}
  [AddCommGroup A] [Module ℝ A] [AddCommGroup C] [Module ℝ C]
  [∀ j, AddCommGroup (N j)] [∀ j, Module ℝ (N j)]
  [∀ j, AddCommGroup (Z j)] [∀ j, Module ℝ (Z j)]


variable (V : (A × (∀ j, N j)) →ₗ[ℝ] (C × (∀ j, Z j))) (W : (C × (∀ j, Z j)) → (A × (∀ j, N j)))
  (F : A →ₗ[ℝ] C) (G : (N false × N true) →ₗ[ℝ] C)
  (H : ∀ j, A →ₗ[ℝ] Z j) (K : ∀ j, N j →ₗ[ℝ] Z j)
  (B : C → A) (L : ∀ j, C → N j)
  (I : ∀ j, Z j → A) (J : ∀ j, Z j → N j)

theorem tests_of_blocks
    (hV₁ : ∀ x, (V x).1 = F x.1 + G (x.2 false,x.2 true))
    (hV₂ : ∀ x j, (V x).2 j = -(H j x.1) + K j (x.2 j))
    (hW₁ : ∀ y, (W y).1 = B y.1 - I false (y.2 false) - I true (y.2 true))
    (hW₂ : ∀ y j, (W y).2 j = L j y.1 + J j (y.2 j))
    (hI₀ : ∀ j, I j 0 = 0) (hI : ∀ j z, I j (-z) = -(I j z))
    (hJ₀ : ∀ j, J j 0 = 0)
    (ha : ∀ a, B (F a) + (I false (H false a) + I true (H true a)) = a)
    (hn : ∀ (n : ∀ j, N j) j, L j (G (n false,n true)) + J j (K j (n j)) = n j)
    (hc : ∀ c, F (B c) + G (L false c,L true c) = c)
    (hz : ∀ j z, H j (I j z) + K j (J j z) = z)
    (h₁ : ∀ z, H false (I true z) = 0)
    (h₂ : ∀ z, H true (I false z) = 0)
    (hX : ∀ c j, H j (B c) = K j (L j c)) :
    ReadTests V W := by
  constructor
  · intro a
    rw [hW₁,hV₁,hV₂,hV₂]
    change B (F a + G 0) - I false (-(H false a) + K false 0) -
        I true (-(H true a) + K true 0) = a
    rw [map_zero,map_zero,map_zero,add_zero,add_zero,add_zero,hI,hI,sub_neg_eq_add,sub_neg_eq_add,add_assoc,ha]
  · intro n
    funext j
    rw [hW₂,hV₁,hV₂]
    change L j (F 0 + G (n false,n true)) + J j (-(H j 0) + K j (n j)) = n j
    rw [map_zero,map_zero,neg_zero,zero_add,zero_add,hn]
  · intro c
    rw [hV₁,hW₁,hW₂,hW₂]
    change F (B c - I false 0 - I true 0) + G (L false c + J false 0,L true c + J true 0) = c
    rw [hI₀,hI₀,hJ₀,hJ₀,sub_zero,sub_zero,add_zero,add_zero,hc]
  · intro y
    funext j
    rw [hV₂,hW₁,hW₂,map_sub,map_sub,map_add,hX]
    cases j with
    | false =>
      rw [h₁]
      calc
        _ = H false (I false (y.2 false)) + K false (J false (y.2 false)) := by abel
        _ = _ := hz false (y.2 false)
    | true =>
      rw [h₂]
      calc
        _ = H true (I true (y.2 true)) + K true (J true (y.2 true)) := by abel
        _ = _ := hz true (y.2 true)

#print axioms tests_of_blocks
end Knot036.Excision
end
