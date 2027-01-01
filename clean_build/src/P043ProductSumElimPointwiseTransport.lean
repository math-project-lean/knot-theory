import Mathlib.Algebra.Notation.Prod
import Mathlib.Data.Sum.Basic

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxRecDepth 8192

namespace P043ProductSumElimPointwiseTransport
universe uA uB uI uJ uZ uD uR

/-- Canonical product addition and the original application-after-Sum.elim shape. -/
theorem addAt {A : Type uA} {B : Type uB} {I : Type uI} {J : Type uJ}
    {Z : Type uZ} {D : Type uD} [Add A] [Add B]
    (op : D → D → D) (f : B → I → Z → D) (g : A → J → Z → D)
    (hf : ∀ b₁ b₂ i z, f (b₁ + b₂) i z = op (f b₁ i z) (f b₂ i z))
    (hg : ∀ a₁ a₂ j z, g (a₁ + a₂) j z = op (g a₁ j z) (g a₂ j z))
    (a b : A × B) (i : Sum I J) (z : Z) :
    (Sum.elim (f ((a + b).2)) (g ((a + b).1)) i) z =
      op ((Sum.elim (f a.2) (g a.1) i) z) ((Sum.elim (f b.2) (g b.1) i) z) := by
  cases i with
  | inl i => exact hf a.2 b.2 i z
  | inr j => exact hg a.1 b.1 j z

/-- Canonical product scalar action at one fixed scalar, with arbitrary output map. -/
theorem smulAt {R : Type uR} {A : Type uA} {B : Type uB}
    {I : Type uI} {J : Type uJ} {Z : Type uZ} {D : Type uD}
    [SMul R A] [SMul R B] (c : R)
    (op : D → D) (f : B → I → Z → D) (g : A → J → Z → D)
    (hf : ∀ b i z, f (c • b) i z = op (f b i z))
    (hg : ∀ a j z, g (c • a) j z = op (g a j z))
    (a : A × B) (i : Sum I J) (z : Z) :
    (Sum.elim (f ((c • a).2)) (g ((c • a).1)) i) z =
      op ((Sum.elim (f a.2) (g a.1) i) z) := by
  cases i with
  | inl i => exact hf a.2 i z
  | inr j => exact hg a.1 j z

#print axioms addAt
#print axioms smulAt
end P043ProductSumElimPointwiseTransport
