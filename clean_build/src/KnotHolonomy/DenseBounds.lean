import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic

/-!
# Elementary consequences of dense spectral data

These statements concern continuous real functions and numerical bounds. They
make no assertion that a function is an actual knot or instanton invariant.
-/

namespace KnotHolonomy

open Set

/-- A continuous inequality known on a dense set holds everywhere. -/
theorem le_of_dense_set {X : Type*} [TopologicalSpace X]
    {D : Set X} (hD : Dense D) {f g : X → ℝ}
    (hf : Continuous f) (hg : Continuous g)
    (h : ∀ x ∈ D, f x ≤ g x) : ∀ x, f x ≤ g x := by
  have hsub : closure D ⊆ {x | f x ≤ g x} :=
    closure_minimal h (isClosed_le hf hg)
  intro x
  exact hsub (hD x)

/-- Identifying a spectral value with a continuous action on a dense set is
sufficient to extend a crossing-cost estimate to a limiting endpoint. -/
theorem action_cost_of_dense {X : Type*} [TopologicalSpace X]
    {D : Set X} (hD : Dense D) {action omega spectral : X → ℝ}
    (ha : Continuous action) (ho : Continuous omega) (P : ℝ)
    (heq : ∀ x ∈ D, spectral x = action x)
    (hcost : ∀ x ∈ D, spectral x ≤ 8 * P * (omega x) ^ 2) :
    ∀ x, action x ≤ 8 * P * (omega x) ^ 2 := by
  apply le_of_dense_set hD ha (by fun_prop)
  intro x hx
  rw [← heq x hx]
  exact hcost x hx

/-- Integer-valued crossing counts turn a real lower bound into a ceiling bound. -/
theorem nat_ceiling_bound {m : ℝ} {P : ℕ} (h : m / 87 ≤ (P : ℝ)) :
    Nat.ceil (m / 87) ≤ P := Nat.ceil_le.mpr h

/-- Any numerical family satisfying the proved linear lower bound is unbounded.
Applying this to unknotting numbers still requires a separate geometric bridge. -/
theorem unbounded_of_linear_lower_bound (f : ℕ → ℕ)
    (h : ∀ m : ℕ, 2 ≤ m → (m : ℝ) / 87 ≤ (f m : ℝ)) :
    ∀ N : ℕ, ∃ m : ℕ, 2 ≤ m ∧ N < f m := by
  intro N
  refine ⟨87 * (N + 1), by omega, ?_⟩
  have hh := h (87 * (N + 1)) (by omega)
  have hcast : (N : ℝ) + 1 ≤ (f (87 * (N + 1)) : ℝ) := by
    convert hh using 1; push_cast; ring
  have hlt : (N : ℝ) < (f (87 * (N + 1)) : ℝ) := by linarith
  exact_mod_cast hlt

end KnotHolonomy