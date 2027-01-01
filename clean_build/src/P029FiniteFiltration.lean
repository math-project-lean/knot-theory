import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.Complex.Module
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Choose
import Lean.Elab.Tactic.Omega

/-!
Finite filtration elimination used by the original P029 Čech comparison.
This lemma does not assume a global de Rham comparison.  Its local lowering
step must be supplied from the fixed DR03 comparison on each original cell.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option warningAsError false

namespace P029FiniteFiltration

variable {A B C : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]

/-- Finite exactness by eliminating one filtration layer at a time. -/
theorem primitive_of_finite_lowering
    (d : A →+ B) (e : B →+ C) (ed : ∀ a, e (d a) = 0)
    (F : ℕ → B → Prop)
    (zero : ∀ b, F 0 b → b = 0)
    (lower : ∀ r b, e b = 0 → F (r+1) b → ∃ a, F r (b - d a)) :
    ∀ r b, e b = 0 → F r b → ∃ a, d a = b := by
  intro r
  induction r with
  | zero =>
    intro b hb hF
    exact ⟨0, (map_zero d).trans (zero b hF).symm⟩
  | succ r ih =>
    intro b hb hF
    obtain ⟨a,ha⟩ := lower r b hb hF
    have he : e (b - d a) = 0 := by rw [map_sub, hb, ed a, sub_self]
    obtain ⟨a',ha'⟩ := ih (b - d a) he ha
    refine ⟨a' + a, ?_⟩
    rw [map_add, ha', sub_add_cancel]

/-- Exactness of a finite upper triangular total differential.  The
hypotheses are its literal column formulas and exactness of the individual
vertical complexes.  In the application the columns are the original
Čech degrees of the integration mapping cone. -/
theorem primitive_of_finite_columns
    (d : A →+ B) (e : B →+ C) (ed : ∀ a, e (d a) = 0)
    (N : ℕ) (U V W : ℕ → Type*)
    [∀ p, AddCommGroup (U p)] [∀ p, AddCommGroup (V p)]
    [∀ p, AddCommGroup (W p)]
    (component : ∀ p, B →+ V p)
    (verticalD : ∀ p, U p →+ V p)
    (verticalE : ∀ p, V p →+ W p)
    (insert : ∀ p, U p →+ A)
    (components_zero : ∀ b, (∀ p, p < N → component p b = 0) → b = 0)
    (leading_closed : ∀ p b, p < N → e b = 0 →
      (∀ i, i < p → component i b = 0) → verticalE p (component p b) = 0)
    (vertical_exact : ∀ p v, p < N → verticalE p v = 0 →
      ∃ u, verticalD p u = v)
    (insert_current : ∀ p u, p < N → component p (d (insert p u)) = verticalD p u)
    (insert_below : ∀ p u i, p < N → i < p → component i (d (insert p u)) = 0)
    (b : B) (hb : e b = 0) : ∃ a, d a = b := by
  have elimination : ∀ p, p ≤ N → ∃ a, ∀ i, i < p → component i (b - d a) = 0 := by
    intro p
    induction p with
    | zero =>
      intro hp
      exact ⟨0, by intro i hi; omega⟩
    | succ p ih =>
      intro hp
      obtain ⟨a,ha⟩ := ih (by omega)
      have he : e (b - d a) = 0 := by rw [map_sub, hb, ed a, sub_self]
      obtain ⟨u,hu⟩ := vertical_exact p (component p (b - d a)) (by omega)
        (leading_closed p (b - d a) (by omega) he ha)
      refine ⟨a + insert p u, ?_⟩
      intro i hi
      have eq_residual : b - d (a + insert p u) = (b - d a) - d (insert p u) := by
        rw [map_add]
        abel
      rw [eq_residual, map_sub]
      by_cases hip : i = p
      · subst i
        rw [insert_current p u (by omega), hu, sub_self]
      · rw [ha i (by omega), insert_below p u i (by omega) (by omega), sub_self]
  obtain ⟨a,ha⟩ := elimination N le_rfl
  exact ⟨a, (sub_eq_zero.mp (components_zero (b - d a) ha)).symm⟩

/-- A closed target representative lifts modulo an actual coboundary; a
source representative whose image is exact has an actual primitive. These
are the two equations needed to build the genuine cohomology isomorphism. -/
structure ComparisonWitness
    (A B : ℕ → Type*) [∀ q, AddCommGroup (A q)] [∀ q, AddCommGroup (B q)]
    (dA : ∀ q, A q →+ A (q+1)) (dB : ∀ q, B q →+ B (q+1))
    (f : ∀ q, A q →+ B q) : Prop where
  lift_zero : ∀ b : B 0, dB 0 b = 0 → ∃ a : A 0, dA 0 a = 0 ∧ f 0 a = b
  lift_succ : ∀ q (b : B (q+1)), dB (q+1) b = 0 →
    ∃ (a : A (q+1)) (c : B q), dA (q+1) a = 0 ∧ b - f (q+1) a = dB q c
  kernel_zero : ∀ a : A 0, dA 0 a = 0 → f 0 a = 0 → a = 0
  kernel_succ : ∀ q (a : A (q+1)) (c : B q),
    dA (q+1) a = 0 → f (q+1) a = dB q c → ∃ b : A q, dA q b = a

section Comparison
variable (X Y : ℕ → Type*) [∀ q, AddCommGroup (X q)] [∀ q, AddCommGroup (Y q)]
variable (dX : ∀ q, X q →+ X (q+1)) (dY : ∀ q, Y q →+ Y (q+1))
variable (f : ∀ q, X q →+ Y q)

/-- Local positive exactness and the literal degree-zero comparison suffice
for all four cocycle equations. -/
theorem comparison_of_h0_and_positive
    (lift0 : ∀ b : Y 0, dY 0 b = 0 → ∃ a : X 0, dX 0 a = 0 ∧ f 0 a = b)
    (ker0 : ∀ a : X 0, dX 0 a = 0 → f 0 a = 0 → a = 0)
    (exactX : ∀ q (a : X (q+1)), dX (q+1) a = 0 → ∃ u, dX q u = a)
    (exactY : ∀ q (b : Y (q+1)), dY (q+1) b = 0 → ∃ v, dY q v = b) :
    ComparisonWitness X Y dX dY f where
  lift_zero := lift0
  lift_succ q b hb := by
    obtain ⟨v,hv⟩ := exactY q b hb
    exact ⟨0,v,map_zero _,by rw [map_zero,sub_zero,hv]⟩
  kernel_zero := ker0
  kernel_succ q a _ ha _ := exactX q a ha

variable (comm : ∀ q a, dY q (f q a) = f (q+1) (dX q a))
variable (h : ComparisonWitness X Y dX dY f)
include comm h

/-- First mapping-cone degree; the correction has no negative-degree term. -/
theorem cone_primitive_zero
    (a : X 1) (b : Y 0) (ha : dX 1 a = 0) (hb : dY 0 b = f 1 a) :
    ∃ u : X 0, dX 0 u = a ∧ f 0 u = b := by
  obtain ⟨u,hu⟩ := h.kernel_succ 0 a b ha hb.symm
  have hz : dY 0 (b - f 0 u) = 0 := by
    rw [map_sub, hb, comm, hu, sub_self]
  obtain ⟨w,hw,hfw⟩ := h.lift_zero (b - f 0 u) hz
  refine ⟨u+w, ?_, ?_⟩
  · rw [map_add, hu, hw, add_zero]
  · rw [map_add,hfw]
    abel

/-- Every positive local mapping-cone cocycle has a displayed primitive,
with both the form and cochain correction in their original degrees. -/
theorem cone_primitive_succ (q : ℕ)
    (a : X (q+2)) (b : Y (q+1))
    (ha : dX (q+2) a = 0) (hb : dY (q+1) b = f (q+2) a) :
    ∃ (u : X (q+1)) (v : Y q), dX (q+1) u = a ∧ b - f (q+1) u = dY q v := by
  obtain ⟨u,hu⟩ := h.kernel_succ (q+1) a b ha hb.symm
  have hz : dY (q+1) (b - f (q+1) u) = 0 := by
    rw [map_sub, hb, comm, hu, sub_self]
  obtain ⟨w,v,hw,hv⟩ := h.lift_succ q (b - f (q+1) u) hz
  refine ⟨u+w,v,?_,?_⟩
  · rw [map_add, hu, hw, add_zero]
  · rw [map_add]
    calc
      b - (f (q+1) u + f (q+1) w) = (b - f (q+1) u) - f (q+1) w := by abel
      _ = dY q v := hv
end Comparison

end P029FiniteFiltration
