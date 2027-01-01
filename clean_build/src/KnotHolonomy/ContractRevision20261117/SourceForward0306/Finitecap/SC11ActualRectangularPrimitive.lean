import KnotHolonomy.ContractRevision20261117.SourceForward0306.External.E01
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open Set MeasureTheory
open scoped Topology ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC11
open External.E01
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
def I (R : ℝ) (f : ℝ → E) : E := ∫ x in (-R)..R,f x
def J (w : E) (t : ℝ) : E := kernel t • w
def H (R : ℝ) (f : ℝ → E) (t : ℝ) : E := (∫ x in (-R)..t,f x) - cumulativeMass t • I R f
theorem H_hasDerivAt (R : ℝ) (f : ℝ → E) (hf : Continuous f) (t : ℝ) :
    HasDerivAt (H R f) (f t - J (I R f) t) t := by
  exact ((hf.integral_hasStrictDerivAt (-R) t).hasDerivAt).sub ((cumulativeMass_hasDerivAt t).smul_const (I R f))
theorem H_support (R : ℝ) (hR : epsilon ≤ R) (f : ℝ → E) (hf : Continuous f)
    (hs : Function.support f ⊆ Icc (-R) R) : Function.support (H R f) ⊆ Icc (-R) R := by
  intro t ht
  have hr : 0 ≤ R := (by norm_num [epsilon,rho] : 0 ≤ epsilon).trans hR
  by_contra h
  apply ht
  rcases not_and_or.mp h with hl | hr'
  · have hl : t < -R := lt_of_not_ge hl
    rw [H,cumulativeMass_left t (by linarith),zero_smul,sub_zero,intervalIntegral.integral_symm]
    have hz : (∫ x in t..(-R),f x) = 0 := by
      rw [intervalIntegral.integral_of_le hl.le]
      apply setIntegral_eq_zero_of_forall_eq_zero
      intro x hx
      by_cases hx' : x = -R
      · subst x
        have hc : f (-R) = 0 := by
          have sub : Iio (-R) ⊆ {y | f y = 0} := fun y hy => by
            by_contra hh
            exact (not_le.mpr hy) (hs hh).1
          apply closure_minimal sub (isClosed_eq hf continuous_const)
          simp
        exact hc
      · by_contra hh; exact (not_le.mpr (lt_of_le_of_ne hx.2 hx')) (hs hh).1
    rw [hz,neg_zero]
  · have htR : R < t := lt_of_not_ge hr'
    rw [H,cumulativeMass_right t (by linarith),one_smul]
    have hz : (∫ x in R..t,f x) = 0 := by
      rw [intervalIntegral.integral_of_le htR.le]
      apply setIntegral_eq_zero_of_forall_eq_zero
      intro x hx
      by_contra hh; exact (not_le.mpr hx.1) (hs hh).2
    rw [← intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable (-R) R) (hf.intervalIntegrable R t),hz,add_zero]
    exact sub_self _
theorem I_J (R : ℝ) (hR : epsilon ≤ R) (w : E) : I R (J w) = w := by
  change (∫ t in (-R)..R, kernel t • w) = w
  rw [intervalIntegral.integral_smul_const]
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := -R) (b := R) (fun t _ => cumulativeMass_hasDerivAt t) (kernel_smooth.continuous.intervalIntegrable (-R) R)
  rw [cumulativeMass_right R hR,cumulativeMass_left (-R) (neg_le_neg hR),sub_zero] at h
  rw [h,one_smul]
#print axioms I_J
#print axioms H_hasDerivAt
#print axioms H_support
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC11
