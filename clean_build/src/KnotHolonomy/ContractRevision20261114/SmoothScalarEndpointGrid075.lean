import Mathlib.Topology.UnitInterval
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Range
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
Finite scalar endpoint algebra, independent of weak eta and of any chosen
phase representation. A potential gives a flat scalar cell; glued cell
increments telescope over a finite rectangular grid. Actual open-cover
cell supply and shared-edge compatibility remain separate producer duties.
No cell/grid/period condition is added to the original SOURCE. UNBUILT.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
open scoped BigOperators

namespace KnotHolonomy.ContractRevision20261114.SmoothScalarEndpointGrid075

private theorem sum_successive_sub (f : ℕ → ℝ) (N : ℕ) :
    (∑ i ∈ Finset.range N, (f (i+1)-f i)) = f N-f 0 := by
  induction N with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ,ih]; ring

/-- Four values of the same scalar phase, with the chronological signs. -/
theorem scalarCell_flat (a b c d : ℝ) :
    (b-a)+(d-b) = (c-a)+(d-c) := by ring

/-- Sum of the cell equations: top minus bottom equals right minus left.
The hypotheses belong to this generic finite lemma, not to SOURCE. -/
theorem scalarGrid_boundary
    (horizontal vertical : ℕ → ℕ → ℝ) (N M : ℕ)
    (hcell : ∀ i < N, ∀ j < M,
      horizontal i j+vertical (i+1) j = vertical i j+horizontal i (j+1)) :
    (∑ i ∈ Finset.range N, horizontal i M) -
        (∑ i ∈ Finset.range N, horizontal i 0) =
      (∑ j ∈ Finset.range M, vertical N j) -
        (∑ j ∈ Finset.range M, vertical 0 j) := by
  let row : ℕ → ℝ := fun j => ∑ i ∈ Finset.range N, horizontal i j
  have hstep (j : ℕ) (hj : j < M) : row (j+1)-row j = vertical N j-vertical 0 j := by
    change (∑ i ∈ Finset.range N, horizontal i (j+1)) -
        (∑ i ∈ Finset.range N, horizontal i j) = _
    rw [← Finset.sum_sub_distrib]
    calc
      (∑ i ∈ Finset.range N, (horizontal i (j+1)-horizontal i j)) =
          ∑ i ∈ Finset.range N, (vertical (i+1) j-vertical i j) := by
        apply Finset.sum_congr rfl
        intro i hi
        have h := hcell i (Finset.mem_range.mp hi) j hj
        linarith
      _ = vertical N j-vertical 0 j := sum_successive_sub (fun i => vertical i j) N
  have he : (∑ j ∈ Finset.range M, (row (j+1)-row j)) =
      ∑ j ∈ Finset.range M, (vertical N j-vertical 0 j) := by
    apply Finset.sum_congr rfl
    intro j hj
    exact hstep j (Finset.mem_range.mp hj)
  rw [sum_successive_sub,Finset.sum_sub_distrib] at he
  exact he

/-- Fixed endpoint columns have zero scalar increment, so the two
horizontal boundary transports agree without any exponentiation. -/
theorem scalarGrid_fixedEnds
    (horizontal vertical : ℕ → ℕ → ℝ) (N M : ℕ)
    (hcell : ∀ i < N, ∀ j < M,
      horizontal i j+vertical (i+1) j = vertical i j+horizontal i (j+1))
    (hleft : ∀ j < M, vertical 0 j = 0)
    (hright : ∀ j < M, vertical N j = 0) :
    (∑ i ∈ Finset.range N, horizontal i M) =
      ∑ i ∈ Finset.range N, horizontal i 0 := by
  have hl : (∑ j ∈ Finset.range M, vertical 0 j) = 0 :=
    Finset.sum_eq_zero (fun j hj => hleft j (Finset.mem_range.mp hj))
  have hr : (∑ j ∈ Finset.range M, vertical N j) = 0 :=
    Finset.sum_eq_zero (fun j hj => hright j (Finset.mem_range.mp hj))
  have hb := scalarGrid_boundary horizontal vertical N M hcell
  rw [hl,hr,sub_self] at hb
  exact sub_eq_zero.mp hb

end KnotHolonomy.ContractRevision20261114.SmoothScalarEndpointGrid075
end
