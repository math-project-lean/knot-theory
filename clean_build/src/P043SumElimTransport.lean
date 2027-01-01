import Mathlib.Data.Sum.Basic


/-! Pointwise transport through the original sum index, with no algebraic assumptions. -/
namespace P043SumElimTransport

universe u v w

theorem binary {α : Type u} {β : Type v} {δ : Type w}
    (op : δ → δ → δ)
    (f₀ f₁ f₂ : α → δ) (g₀ g₁ g₂ : β → δ)
    (hf : ∀ a, f₀ a = op (f₁ a) (f₂ a))
    (hg : ∀ b, g₀ b = op (g₁ b) (g₂ b))
    (i : Sum α β) :
    Sum.elim f₀ g₀ i = op (Sum.elim f₁ g₁ i) (Sum.elim f₂ g₂ i) := by
  cases i with
  | inl a => exact hf a
  | inr b => exact hg b

theorem unary {α : Type u} {β : Type v} {δ : Type w}
    (op : δ → δ)
    (f₀ f₁ : α → δ) (g₀ g₁ : β → δ)
    (hf : ∀ a, f₀ a = op (f₁ a))
    (hg : ∀ b, g₀ b = op (g₁ b))
    (i : Sum α β) :
    Sum.elim f₀ g₀ i = op (Sum.elim f₁ g₁ i) := by
  cases i with
  | inl a => exact hf a
  | inr b => exact hg b

end P043SumElimTransport

#print axioms P043SumElimTransport.binary
#print axioms P043SumElimTransport.unary
