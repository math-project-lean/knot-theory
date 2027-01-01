import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.UnitInterval
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
A separate real FTC helper: actual derivatives on each closed subinterval
and an interval-integrable real integrand identify the endpoint sum with
the interval integral. The theorem/type/body is copied literally from the
original scalar readback, without importing its weak-eta phase atlas.
The derivative/integrability inputs belong to this generic helper; the
actual S smooth-curve caller must still supply them internally. No such
hypothesis is promoted to SOURCE, no period exponential is inverted, and
no actual meridian/late-hR/legacy-representation bridge is asserted here.
SOURCE_ONLY/UNBUILT.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
open Set Function MeasureTheory
open scoped Topology unitInterval BigOperators

namespace KnotHolonomy.ContractRevision20261114.ScalarSubdivisionFTC075

theorem scalarSubdivision_FTC {X J : Type*}
    (gamma : ℝ → X) (ell : ℝ) (hell : 0 < ell)
    (t : ℕ → I) (ht0 : t 0 = 0) (ht : Monotone t) (N : ℕ) (htN : t N = 1)
    (chart : ℕ → J) (psi : J → X → ℝ)
    (a : ℝ → ℝ) (hint : IntervalIntegrable a volume 0 ell)
    (hderiv : ∀ i < N, ∀ x ∈ uIcc (ell*(t i : ℝ)) (ell*(t (i+1) : ℝ)),
      HasDerivAt (fun y => psi (chart i) (gamma y)) (a x) x) :
    (∑ i ∈ Finset.range N,
      (psi (chart i) (gamma (ell*(t (i+1) : ℝ))) -
       psi (chart i) (gamma (ell*(t i : ℝ))))) = ∫ x in (0 : ℝ)..ell, a x := by
  have hi (i : ℕ) : IntervalIntegrable a volume (ell*(t i : ℝ)) (ell*(t (i+1) : ℝ)) := by
    apply hint.mono_set
    have hti : (t i : ℝ) ≤ (t (i+1) : ℝ) := ht (Nat.le_succ i)
    rw [uIcc_of_le (mul_le_mul_of_nonneg_left hti hell.le),uIcc_of_le hell.le]
    exact Icc_subset_Icc (mul_nonneg hell.le (t i).property.1)
      (mul_le_of_le_one_right hell.le (t (i+1)).property.2)
  have hs : (∑ i ∈ Finset.range N,
      (psi (chart i) (gamma (ell*(t (i+1) : ℝ))) -
       psi (chart i) (gamma (ell*(t i : ℝ))))) =
      ∑ i ∈ Finset.range N, ∫ x in (ell*(t i : ℝ))..(ell*(t (i+1) : ℝ)), a x := by
    apply Finset.sum_congr rfl
    intro i hiN
    exact (intervalIntegral.integral_eq_sub_of_hasDerivAt
      (hderiv i (Finset.mem_range.mp hiN)) (hi i)).symm
  rw [hs]
  have hsum := intervalIntegral.sum_integral_adjacent_intervals
    (a := fun i => ell*(t i : ℝ)) (n := N) (fun i _ => hi i)
  simpa only [ht0,htN,Set.Icc.coe_zero,Set.Icc.coe_one,mul_zero,mul_one] using hsum

end KnotHolonomy.ContractRevision20261114.ScalarSubdivisionFTC075
end
