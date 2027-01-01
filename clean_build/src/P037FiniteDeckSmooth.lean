import P037FiniteDeckFromPeriod
import Mathlib.Geometry.Manifold.Diffeomorph

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
open Function
open scoped Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P037OriginalFlat
universe u v w
variable {M : Type u} [TopologicalSpace M]
  {E : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type w} [TopologicalSpace H] [ChartedSpace H M]
  (I : ModelWithCorners ℝ E H) (f : M ≃ₜ M)
  (hf : ContMDiff I I ∞ f)

include hf in
theorem nativeIterateHomeomorph_smooth (r : ℕ) :
    ContMDiff I I ∞ (nativeIterateHomeomorph f r) := by
  induction r with
  | zero => exact contMDiff_id
  | succ r ih => exact hf.comp ih

variable {n : ℕ} [NeZero n] (period : ∀ p : M, f^[n] p = p)

include period in
theorem nativeFiniteDeck_inverse (k : ZMod n) :
    ((nativeFiniteDeck f k).symm : M → M) = nativeFiniteDeck f (-k) := by
  funext p
  apply (nativeFiniteDeck f k).injective
  rw [Homeomorph.apply_symm_apply, ←nativeFiniteDeck_add f period k (-k) p,
    add_neg_cancel,nativeFiniteDeck_zero]

def nativeFiniteDiffeomorph (k : ZMod n) : Diffeomorph I I M M ∞ where
  toEquiv := (nativeFiniteDeck f k).toEquiv
  contMDiff_toFun := nativeIterateHomeomorph_smooth I f hf k.val
  contMDiff_invFun := by
    change ContMDiff I I ∞ ((nativeFiniteDeck f k).symm : M → M)
    rw [nativeFiniteDeck_inverse f period k]
    exact nativeIterateHomeomorph_smooth I f hf (-k).val

theorem nativeFiniteDiffeomorph_value (k : ZMod n) (p : M) :
    nativeFiniteDiffeomorph I f hf period k p = nativeFiniteDeck f k p := rfl

#print axioms nativeFiniteDiffeomorph
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P037OriginalFlat
