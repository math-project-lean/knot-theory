import KnotHolonomy.ContractRevision20261031.FixedRootAffineSubdivision
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
The linear part of the SAME finite affine transport is the original root
rotation by the sum of its literal endpoint phase differences. FTC reads
that sum as MINUS the integral of the original phase derivative. The
negative sign is derived from psi(start)-psi(end); it is not an assumed
holonomy convention. No global SU2 lift is needed. SOURCE_ONLY.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
open Set Function MeasureTheory
open scoped Topology unitInterval BigOperators

namespace KnotHolonomy.ContractRevision20261031.FixedRootPhaseFTC
open FixedRootAffineOverlap FixedRootAffineSubdivision

universe u v
variable {X : Type u} {J : Type v}

theorem rootSubdivisionLinear_phase_sum (gamma : I → X) (t : ℕ → I) (chart : ℕ → J)
    (psi : J → X → ℝ) (N : ℕ) :
    rootSubdivisionLinear gamma t chart psi N =
      rootPhaseLinear (∑ i ∈ Finset.range N,
        (psi (chart i) (gamma (t i))-psi (chart i) (gamma (t (i+1))))) := by
  induction N with
  | zero =>
    apply LinearMap.ext
    intro v
    funext c
    fin_cases c <;> simp [rootSubdivisionLinear,rootPhaseLinear,rootPhaseRotate]
  | succ n ih =>
    rw [rootSubdivisionLinear,ih,Finset.sum_range_succ]
    apply LinearMap.ext
    intro v
    funext c
    change rootPhaseRotate (psi (chart n) (gamma (t n))-psi (chart n) (gamma (t (n+1))))
      (rootPhaseRotate (∑ i ∈ Finset.range n,
        (psi (chart i) (gamma (t i))-psi (chart i) (gamma (t (i+1))))) v) c = _
    rw [← rootPhaseRotate_add,add_comm]
    rfl

/-- Exact negative phase integral in the original positive angular
parametrization. The actual caller supplies the local derivative and its
integrability from the same original connection. -/
theorem rootSubdivisionLinear_phase_FTC
    (gamma : ℝ → X) (ell : ℝ) (hell : 0 < ell)
    (t : ℕ → I) (ht0 : t 0 = 0) (ht : Monotone t) (N : ℕ) (htN : t N = 1)
    (chart : ℕ → J) (psi : J → X → ℝ)
    (a : ℝ → ℝ) (hint : IntervalIntegrable a volume 0 ell)
    (hderiv : ∀ i < N, ∀ x ∈ uIcc (ell*(t i : ℝ)) (ell*(t (i+1) : ℝ)),
      HasDerivAt (fun y => psi (chart i) (gamma y)) (a x) x) :
    rootSubdivisionLinear (fun z => gamma (ell*(z : ℝ))) t chart psi N =
      rootPhaseLinear (-(∫ x in (0 : ℝ)..ell, a x)) := by
  have hi (i : ℕ) : IntervalIntegrable a volume (ell*(t i : ℝ)) (ell*(t (i+1) : ℝ)) := by
    apply hint.mono_set
    have hti : (t i : ℝ) ≤ (t (i+1) : ℝ) := ht (Nat.le_succ i)
    rw [uIcc_of_le (mul_le_mul_of_nonneg_left hti hell.le),
      uIcc_of_le hell.le]
    exact Icc_subset_Icc (mul_nonneg hell.le (t i).property.1)
      (mul_le_of_le_one_right hell.le (t (i+1)).property.2)
  have hs : (∑ i ∈ Finset.range N,
      (psi (chart i) (gamma (ell*(t i : ℝ)))-psi (chart i) (gamma (ell*(t (i+1) : ℝ))))) =
      -(∑ i ∈ Finset.range N, ∫ x in (ell*(t i : ℝ))..(ell*(t (i+1) : ℝ)), a x) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i hiN
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (hderiv i (Finset.mem_range.mp hiN)) (hi i)
    rw [h]
    ring
  rw [rootSubdivisionLinear_phase_sum,hs]
  have hsum := intervalIntegral.sum_integral_adjacent_intervals
    (a := fun i => ell*(t i : ℝ)) (n := N) (fun i _ => hi i)
  have he : (∑ i ∈ Finset.range N,
      ∫ x in (ell*(t i : ℝ))..(ell*(t (i+1) : ℝ)), a x) = ∫ x in (0 : ℝ)..ell, a x := by
    simpa only [ht0,htN,Set.Icc.coe_zero,Set.Icc.coe_one,mul_zero,mul_one] using hsum
  rw [he]

#print axioms rootSubdivisionLinear_phase_sum
#print axioms rootSubdivisionLinear_phase_FTC
end KnotHolonomy.ContractRevision20261031.FixedRootPhaseFTC
end
