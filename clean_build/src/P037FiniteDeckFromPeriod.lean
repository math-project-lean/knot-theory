import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Dynamics.PeriodicPts.Defs
import Mathlib.Data.ZMod.Basic

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
open Function

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P037OriginalFlat
universe u
variable {M : Type u} [TopologicalSpace M]

/-- Iteration of the literal positive native deck homeomorphism. -/
def nativeIterateHomeomorph (f : M ≃ₜ M) : ℕ → M ≃ₜ M
  | 0 => Homeomorph.refl M
  | r+1 => (nativeIterateHomeomorph f r).trans f

theorem nativeIterateHomeomorph_apply (f : M ≃ₜ M) (r : ℕ) (p : M) :
    nativeIterateHomeomorph f r p = f^[r] p := by
  induction r with
  | zero => rfl
  | succ r ih =>
    change f (nativeIterateHomeomorph f r p) = f^[r+1] p
    rw [ih, Function.iterate_succ_apply']

/-- A ZMod-labelled family obtained from the original positive generator.
The period proof is used in the action laws, not hidden in the pointmap. -/
def nativeFiniteDeck {n : ℕ} (f : M ≃ₜ M) (k : ZMod n) : M ≃ₜ M :=
  nativeIterateHomeomorph f k.val

theorem nativeFiniteDeck_zero {n : ℕ} (f : M ≃ₜ M) (p : M) :
    nativeFiniteDeck f (0 : ZMod n) p = p := by
  simp [nativeFiniteDeck, nativeIterateHomeomorph]

theorem nativeFiniteDeck_add {n : ℕ} [NeZero n] (f : M ≃ₜ M)
    (period : ∀ p : M, f^[n] p = p) (k l : ZMod n) (p : M) :
    nativeFiniteDeck f (k+l) p = nativeFiniteDeck f k (nativeFiniteDeck f l p) := by
  simp only [nativeFiniteDeck, nativeIterateHomeomorph_apply, ZMod.val_add]
  have hp : Function.IsPeriodicPt (f : M → M) n p := period p
  rw [hp.iterate_mod_apply, Function.iterate_add_apply]

theorem nativeFiniteDeck_positive {n : ℕ} [NeZero n] (f : M ≃ₜ M)
    (period : ∀ p : M, f^[n] p = p) (p : M) :
    nativeFiniteDeck f (1 : ZMod n) p = f p := by
  rw [nativeFiniteDeck, nativeIterateHomeomorph_apply]
  have hval : (1 : ZMod n).val = 1 % n := by
    simpa using (ZMod.val_natCast n 1)
  rw [hval]
  have hp : Function.IsPeriodicPt (f : M → M) n p := period p
  rw [hp.iterate_mod_apply]
  rfl

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P037OriginalFlat
