import KnotHolonomy.ContractRevision20261029.ActualAmbientStokesCutoff

/-! The already verified original Stokes exhaustion scalar supplies the
far time cutoff. A fixed complementary scalar selects the actual end
tail. Their product is compact, lies in t>1, and agrees eventually with
the fixed tail scalar together with its derivative at every fixed time.
SOURCE_ONLY pending kernel validation. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
open Set Function Filter
open scoped Topology ContDiff

namespace KnotHolonomy.ContractRevision20261030.TimeTailCutoffGeometry
open KnotHolonomy.ContractRevision20261029.ActualAmbientStokesCutoff

def timeTailCutoff (R : ℕ) (t : ℝ) : ℝ := 1-stokesCutoffScalar R t

def compactTimeTailCutoff (R n : ℕ) (t : ℝ) : ℝ :=
  timeTailCutoff R t * stokesCutoffScalar n t

theorem timeTailCutoff_contDiff (R : ℕ) : ContDiff ℝ ∞ (timeTailCutoff R) :=
  contDiff_const.sub (stokesCutoffScalar_contDiff R)

theorem compactTimeTailCutoff_contDiff (R n : ℕ) :
    ContDiff ℝ ∞ (compactTimeTailCutoff R n) :=
  (timeTailCutoff_contDiff R).mul (stokesCutoffScalar_contDiff n)

theorem timeTailCutoff_bounds (R : ℕ) (t : ℝ) :
    0 ≤ timeTailCutoff R t ∧ timeTailCutoff R t ≤ 1 := by
  have h := stokesCutoffScalar_bounds R t
  constructor
  · exact sub_nonneg.mpr h.2
  · exact sub_le_self _ h.1

theorem compactTimeTailCutoff_bounds (R n : ℕ) (t : ℝ) :
    0 ≤ compactTimeTailCutoff R n t ∧ compactTimeTailCutoff R n t ≤ 1 := by
  have hR := timeTailCutoff_bounds R t
  have hn := stokesCutoffScalar_bounds n t
  refine ⟨mul_nonneg hR.1 hn.1,?_⟩
  exact (mul_le_mul_of_nonneg_left hn.2 hR.1).trans (by simpa only [mul_one] using hR.2)

theorem timeTailCutoff_eq_zero (R : ℕ) (t : ℝ) (ht : t ≤ (R : ℝ)+2) :
    timeTailCutoff R t = 0 := by
  rw [timeTailCutoff,stokesCutoffScalar_eq_one R t ht,sub_self]

theorem timeTailCutoff_eq_one (R : ℕ) (t : ℝ) (ht : (R : ℝ)+3 ≤ t) :
    timeTailCutoff R t = 1 := by
  rw [timeTailCutoff,stokesCutoffScalar_eq_zero R t ht,sub_zero]

theorem compactTimeTailCutoff_tsupport (R n : ℕ) :
    tsupport (compactTimeTailCutoff R n) ⊆ Icc ((R : ℝ)+2) ((n : ℝ)+3) := by
  apply closure_minimal ?_ isClosed_Icc
  intro t ht
  constructor
  · by_contra hh
    have hz := timeTailCutoff_eq_zero R t (le_of_lt (lt_of_not_ge hh))
    exact ht (by simp only [compactTimeTailCutoff,hz,zero_mul])
  · by_contra hh
    have hz := stokesCutoffScalar_eq_zero n t (le_of_lt (lt_of_not_ge hh))
    exact ht (by simp only [compactTimeTailCutoff,hz,mul_zero])

theorem compactTimeTailCutoff_hasCompactSupport (R n : ℕ) :
    HasCompactSupport (compactTimeTailCutoff R n) :=
  isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) (compactTimeTailCutoff_tsupport R n)

theorem compactTimeTailCutoff_tsupport_tail (R n : ℕ) :
    tsupport (compactTimeTailCutoff R n) ⊆ Ioi (1 : ℝ) := by
  intro t ht
  have hl := (compactTimeTailCutoff_tsupport R n ht).1
  have hR : 0 ≤ (R : ℝ) := Nat.cast_nonneg R
  change 1 < t
  linarith

theorem compactTimeTailCutoff_eventually_eq (R : ℕ) (t : ℝ) :
    ∀ᶠ n : ℕ in atTop,
      compactTimeTailCutoff R n t = timeTailCutoff R t ∧
        deriv (compactTimeTailCutoff R n) t = deriv (timeTailCutoff R) t := by
  obtain ⟨N,hN⟩ := exists_nat_gt t
  filter_upwards [eventually_ge_atTop N] with n hn
  have hcast : (N : ℝ) ≤ n := by exact_mod_cast hn
  have hlt : t < (n : ℝ)+2 := by linarith
  have hnear : stokesCutoffScalar n =ᶠ[𝓝 t] fun _ => (1 : ℝ) := by
    filter_upwards [Iio_mem_nhds hlt] with x hx
    exact stokesCutoffScalar_eq_one n x hx.le
  have heq : compactTimeTailCutoff R n =ᶠ[𝓝 t] timeTailCutoff R := by
    filter_upwards [hnear] with x hx
    simp only [compactTimeTailCutoff,hx,mul_one]
  exact ⟨heq.eq_of_nhds,heq.deriv_eq⟩

theorem timeTailCutoff_deriv_zero_high (R : ℕ) (t : ℝ) (ht : (R : ℝ)+4 ≤ t) :
    deriv (timeTailCutoff R) t = 0 := by
  have hlt : (R : ℝ)+3 < t := by linarith
  have heq : timeTailCutoff R =ᶠ[𝓝 t] fun _ => (1 : ℝ) := by
    filter_upwards [Ioi_mem_nhds hlt] with x hx
    exact timeTailCutoff_eq_one R x hx.le
  rw [heq.deriv_eq,deriv_const]

theorem exists_timeTailCutoff_deriv_bounds :
    ∃ B : ℝ, 0 ≤ B ∧
      (∀ (R : ℕ) (t : ℝ), |deriv (timeTailCutoff R) t| ≤ B) ∧
      ∀ (R n : ℕ) (t : ℝ), |deriv (compactTimeTailCutoff R n) t| ≤ 2*B := by
  obtain ⟨B,hB,hbound⟩ := smoothTransition_deriv_bound
  have hstokes (n : ℕ) (t : ℝ) : |deriv (stokesCutoffScalar n) t| ≤ B := by
    rw [(stokesCutoffScalar_hasDerivAt n t).deriv,abs_neg]
    exact hbound _
  have htail (R : ℕ) (t : ℝ) : |deriv (timeTailCutoff R) t| ≤ B := by
    have hd := (hasDerivAt_const t (1 : ℝ)).sub (stokesCutoffScalar_hasDerivAt R t)
    have he : deriv (timeTailCutoff R) t = deriv Real.smoothTransition (t-((R : ℝ)+2)) := by
      change deriv ((fun _ : ℝ => 1)-stokesCutoffScalar R) t = _
      simpa only [zero_sub,neg_neg] using hd.deriv
    rw [he]
    exact hbound _
  refine ⟨B,hB,htail,?_⟩
  intro R n t
  have ht := timeTailCutoff_bounds R t
  have hn := stokesCutoffScalar_bounds n t
  have hdR := (timeTailCutoff_contDiff R).differentiable (by simp) t
  have hdn := (stokesCutoffScalar_contDiff n).differentiable (by simp) t
  change |deriv ((timeTailCutoff R)*(stokesCutoffScalar n)) t| ≤ 2*B
  rw [deriv_mul hdR hdn]
  calc
    |deriv (timeTailCutoff R) t * stokesCutoffScalar n t +
        timeTailCutoff R t * deriv (stokesCutoffScalar n) t| ≤
        |deriv (timeTailCutoff R) t| * |stokesCutoffScalar n t| +
          |timeTailCutoff R t| * |deriv (stokesCutoffScalar n) t| := by
      simpa only [abs_mul] using abs_add_le
        (deriv (timeTailCutoff R) t * stokesCutoffScalar n t)
        (timeTailCutoff R t * deriv (stokesCutoffScalar n) t)
    _ ≤ B*1 + 1*B := add_le_add
      (mul_le_mul (htail R t) (by simpa only [abs_of_nonneg hn.1] using hn.2)
        (abs_nonneg _) hB)
      (mul_le_mul (by simpa only [abs_of_nonneg ht.1] using ht.2) (hstokes n t)
        (abs_nonneg _) (by norm_num))
    _ = 2*B := by ring

#print axioms compactTimeTailCutoff_contDiff
#print axioms compactTimeTailCutoff_bounds
#print axioms compactTimeTailCutoff_tsupport
#print axioms compactTimeTailCutoff_hasCompactSupport
#print axioms compactTimeTailCutoff_tsupport_tail
#print axioms compactTimeTailCutoff_eventually_eq
#print axioms timeTailCutoff_deriv_zero_high
#print axioms exists_timeTailCutoff_deriv_bounds
end KnotHolonomy.ContractRevision20261030.TimeTailCutoffGeometry
end
