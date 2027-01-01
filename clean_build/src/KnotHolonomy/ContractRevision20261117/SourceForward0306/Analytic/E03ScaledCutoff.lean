import KnotHolonomy.ContractRevision20261117.SourceForward0306.Analytic.E03FiniteCompactIBP
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open scoped Topology ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306
namespace NativeWeakJetFaithfulness
open NativeEuclideanL2

def fixedCoreCutoff (d : ℕ) : ContDiffBump (0 : NativeE d) where
  rIn := 1
  rOut := 2
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

def scaledCoreCutoff (d : ℕ) (R : ℝ) (x : NativeE d) : ℝ := fixedCoreCutoff d (R⁻¹ • x)

theorem scaledCoreCutoff_contDiff (d : ℕ) (R : ℝ) : ContDiff ℝ ∞ (scaledCoreCutoff d R) :=
  (fixedCoreCutoff d).contDiff.comp (by fun_prop)

theorem scaledCoreCutoff_bounds (d : ℕ) (R : ℝ) (x : NativeE d) :
    0 ≤ scaledCoreCutoff d R x ∧ scaledCoreCutoff d R x ≤ 1 :=
  ⟨(fixedCoreCutoff d).nonneg, (fixedCoreCutoff d).le_one⟩

theorem scaledCoreCutoff_one (d : ℕ) (R : ℝ) (hR : 0 < R) (x : NativeE d)
    (hx : ‖x‖ ≤ R) : scaledCoreCutoff d R x = 1 := by
  apply (fixedCoreCutoff d).one_of_mem_closedBall
  change dist (R⁻¹ • x) 0 ≤ 1
  rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR)]
  have h := mul_le_mul_of_nonneg_left hx (inv_nonneg.mpr hR.le)
  have hi : R⁻¹ * R = 1 := inv_mul_cancel₀ hR.ne'
  nlinarith

theorem scaledCoreCutoff_zero (d : ℕ) (R : ℝ) (hR : 0 < R) (x : NativeE d)
    (hx : 2*R ≤ ‖x‖) : scaledCoreCutoff d R x = 0 := by
  apply (fixedCoreCutoff d).zero_of_le_dist
  change 2 ≤ dist (R⁻¹ • x) 0
  rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR)]
  have h := mul_le_mul_of_nonneg_left hx (inv_nonneg.mpr hR.le)
  have hi : R⁻¹ * R = 1 := inv_mul_cancel₀ hR.ne'
  nlinarith

theorem scaledCoreCutoff_support (d : ℕ) (R : ℝ) (hR : 0 < R) :
    tsupport (scaledCoreCutoff d R) ⊆ Metric.closedBall 0 (2*R) := by
  apply closure_minimal _ Metric.isClosed_closedBall
  intro x hx
  change ‖x-0‖ ≤ 2*R
  simp only [sub_zero]
  by_contra hn
  exact hx (scaledCoreCutoff_zero d R hR x (le_of_lt (lt_of_not_ge hn)))

theorem scaledCoreCutoff_compact (d : ℕ) (R : ℝ) (hR : 0 < R) :
    HasCompactSupport (scaledCoreCutoff d R) :=
  (isCompact_closedBall (0 : NativeE d) (2*R)).of_isClosed_subset isClosed_closure
    (scaledCoreCutoff_support d R hR)

theorem scaledCoreCutoff_derivative (d n : ℕ) (R : ℝ) (x : NativeE d) :
    iteratedFDeriv ℝ n (scaledCoreCutoff d R) x =
      (R⁻¹)^n • iteratedFDeriv ℝ n (fixedCoreCutoff d) (R⁻¹ • x) := by
  exact congrFun (iteratedFDeriv_comp_const_smul R⁻¹ (fixedCoreCutoff d).contDiff) x

/-- A single actual fixed bump supplies each requested finite derivative
budget. No uniform-in-all-orders or coefficient C-infinity bound is assumed. -/
theorem scaledCoreCutoff_finite_bounds (d N : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀R : ℝ, 0 < R → ∀n ≤ N, ∀x : NativeE d,
      ‖iteratedFDeriv ℝ n (scaledCoreCutoff d R) x‖ ≤ (R⁻¹)^n * C := by
  obtain ⟨C,hC,hb⟩ := (fixedCoreCutoff d).hasCompactSupport.exists_bound_iteratedFDeriv
    (fixedCoreCutoff d).contDiff N
  refine ⟨C+1,by positivity,?_⟩
  intro R hR n hn x
  rw [scaledCoreCutoff_derivative, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (pow_nonneg (inv_nonneg.mpr hR.le) n)]
  exact mul_le_mul_of_nonneg_left ((hb n hn _).trans (by linarith))
    (pow_nonneg (inv_nonneg.mpr hR.le) n)

end NativeWeakJetFaithfulness
end KnotHolonomy.ContractRevision20261117.SourceForward0306
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.NativeWeakJetFaithfulness.scaledCoreCutoff_one
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.NativeWeakJetFaithfulness.scaledCoreCutoff_compact
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.NativeWeakJetFaithfulness.scaledCoreCutoff_finite_bounds
