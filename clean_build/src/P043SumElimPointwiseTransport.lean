import Mathlib.Data.Sum.Basic


/-! Pointwise transport with the original application-after-Sum.elim shape. -/
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
namespace P043SumElimPointwiseTransport

universe u v w r

theorem binaryAt {α : Type u} {β : Type v} {γ : Type w} {δ : Type r}
    (op : δ → δ → δ)
    (f₀ f₁ f₂ : α → γ → δ) (g₀ g₁ g₂ : β → γ → δ)
    (hf : ∀ a z, f₀ a z = op (f₁ a z) (f₂ a z))
    (hg : ∀ b z, g₀ b z = op (g₁ b z) (g₂ b z))
    (i : Sum α β) (z : γ) :
    (Sum.elim f₀ g₀ i) z =
      op ((Sum.elim f₁ g₁ i) z) ((Sum.elim f₂ g₂ i) z) := by
  cases i with
  | inl a => exact hf a z
  | inr b => exact hg b z

theorem unaryAt {α : Type u} {β : Type v} {γ : Type w} {δ : Type r}
    (op : δ → δ)
    (f₀ f₁ : α → γ → δ) (g₀ g₁ : β → γ → δ)
    (hf : ∀ a z, f₀ a z = op (f₁ a z))
    (hg : ∀ b z, g₀ b z = op (g₁ b z))
    (i : Sum α β) (z : γ) :
    (Sum.elim f₀ g₀ i) z = op ((Sum.elim f₁ g₁ i) z) := by
  cases i with
  | inl a => exact hf a z
  | inr b => exact hg b z

end P043SumElimPointwiseTransport

#print axioms P043SumElimPointwiseTransport.binaryAt
#print axioms P043SumElimPointwiseTransport.unaryAt
