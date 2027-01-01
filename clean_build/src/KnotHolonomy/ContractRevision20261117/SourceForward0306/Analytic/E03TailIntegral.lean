import KnotHolonomy.ContractRevision20261117.SourceForward0306.Analytic.E03TailMajorant
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open scoped Topology ENNReal BigOperators ContDiff
open MeasureTheory Filter
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306
namespace NativeWeakJetFaithfulness
open NativeEuclideanL2 NativeCompactMultipliers NativeMollifiers NativeMollifierApproximation

def cutoffTensorMajorant (d r n : ℕ) (C : ℝ) (f : NativeE d → NativeE r) (x : NativeE d) : ℝ :=
  2 * C^2 * (∑ j ∈ Finset.range (n+1), (n.choose j : ℝ)^2) *
    (∑ j ∈ Finset.range (n+1), ‖iteratedFDeriv ℝ (n-j) f x‖^2) +
    2 * ‖iteratedFDeriv ℝ n f x‖^2

theorem cutoffTensorMajorant_bound (d r N : ℕ) (C : ℝ) (hC : 0 < C)
    (hb : ∀R : ℝ, 1 ≤ R → ∀n ≤ N, ∀x : NativeE d,
      ‖iteratedFDeriv ℝ n (scaledCoreCutoff d R) x‖ ≤ C)
    (f : NativeE d → NativeE r) (hf : ContDiff ℝ ∞ f)
    (R : ℝ) (hR : 1 ≤ R) (n : ℕ) (hn : n ≤ N) (x : NativeE d) :
    ‖iteratedFDeriv ℝ n (fun y => scaledCoreCutoff d R y • f y) x -
      iteratedFDeriv ℝ n f x‖^2 ≤ cutoffTensorMajorant d r n C f x := by
  have hraw := norm_iteratedFDeriv_smul_le (scaledCoreCutoff_contDiff d R) hf x
    (n := n) (by simp)
  have hle : ‖iteratedFDeriv ℝ n (fun y => scaledCoreCutoff d R y • f y) x‖ ≤
      C * ∑ j ∈ Finset.range (n+1), (n.choose j : ℝ) * ‖iteratedFDeriv ℝ (n-j) f x‖ := by
    apply hraw.trans
    calc
      _ ≤ ∑ j ∈ Finset.range (n+1), (n.choose j : ℝ)*C*‖iteratedFDeriv ℝ (n-j) f x‖ := by
        apply Finset.sum_le_sum
        intro j hj
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (hb R hR j ((Nat.le_of_lt_succ (Finset.mem_range.mp hj)).trans hn) x)
          (Nat.cast_nonneg _)) (norm_nonneg _)
      _ = _ := by rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j hj; ring
  have hs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range (n+1))
    (fun j => (n.choose j : ℝ)) (fun j => ‖iteratedFDeriv ℝ (n-j) f x‖)
  have hnon : 0 ≤ ∑ j ∈ Finset.range (n+1), (n.choose j : ℝ) * ‖iteratedFDeriv ℝ (n-j) f x‖ :=
    Finset.sum_nonneg (fun j _ => mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _))
  have hsq : ‖iteratedFDeriv ℝ n (fun y => scaledCoreCutoff d R y • f y) x‖^2 ≤
      C^2 * ((∑ j ∈ Finset.range (n+1), (n.choose j : ℝ)^2) *
        (∑ j ∈ Finset.range (n+1), ‖iteratedFDeriv ℝ (n-j) f x‖^2)) := by
    have h1 := mul_le_mul_of_nonneg_left hs (sq_nonneg C)
    nlinarith [norm_nonneg (iteratedFDeriv ℝ n (fun y => scaledCoreCutoff d R y • f y) x)]
  have hsub := norm_sub_le (iteratedFDeriv ℝ n (fun y => scaledCoreCutoff d R y • f y) x)
    (iteratedFDeriv ℝ n f x)
  unfold cutoffTensorMajorant
  nlinarith [norm_nonneg (iteratedFDeriv ℝ n (fun y => scaledCoreCutoff d R y • f y) x),
    norm_nonneg (iteratedFDeriv ℝ n f x),
    norm_nonneg (iteratedFDeriv ℝ n (fun y => scaledCoreCutoff d R y • f y) x - iteratedFDeriv ℝ n f x),
    sq_nonneg (‖iteratedFDeriv ℝ n (fun y => scaledCoreCutoff d R y • f y) x‖ -
      ‖iteratedFDeriv ℝ n f x‖)]

theorem mollified_cutoff_majorant_integrable (d r m : ℕ) (ε : ℝ) (hε : 0 < ε)
    (J : WeakJetData d r m) (n : ℕ) (hn : n ≤ m) (C : ℝ) :
    Integrable (cutoffTensorMajorant d r n C
      (smoothTest d r ε hε (J.slot (zeroJetIndex d m)))) volume := by
  exact ((integrable_finset_sum _ (fun j hj =>
    mollified_tensor_sq_integrable d r m ε hε J (n-j) ((Nat.sub_le n j).trans hn))).const_mul
      (2*C^2*(∑ j ∈ Finset.range (n+1), (n.choose j : ℝ)^2))).add
    ((mollified_tensor_sq_integrable d r m ε hε J n hn).const_mul 2)

/-- Genuine GLOBAL squared-L2 tail convergence, from an integrable finite
Leibniz majorant and eventual expanding-ball agreement. Local agreement alone
is not used as a surrogate for L2 convergence. -/
theorem mollifiedCutoff_tensor_tail_integral (d r m : ℕ) (ε : ℝ) (hε : 0 < ε)
    (J : WeakJetData d r m) (n : ℕ) (hn : n ≤ m) :
    Tendsto (fun k : ℕ => ∫x, ‖iteratedFDeriv ℝ n
      (mollifiedCutoffSchwartz d r m ε hε (k+1 : ℝ) (by positivity) J) x -
        iteratedFDeriv ℝ n (smoothTest d r ε hε (J.slot (zeroJetIndex d m))) x‖^2)
      atTop (𝓝 0) := by
  let f := smoothTest d r ε hε (J.slot (zeroJetIndex d m))
  have hf : ContDiff ℝ ∞ f := smoothTest_contDiff d r ε hε (J.slot (zeroJetIndex d m))
    ((Lp.memLp (J.slot (zeroJetIndex d m))).locallyIntegrable (by norm_num))
  obtain ⟨C,hC,hb⟩ := scaledCoreCutoff_uniform_finite_bounds d m
  have hmeas : ∀k : ℕ, AEStronglyMeasurable (fun x => ‖iteratedFDeriv ℝ n
      (mollifiedCutoffSchwartz d r m ε hε (k+1 : ℝ) (by positivity) J) x -
      iteratedFDeriv ℝ n f x‖^2) volume := by
    intro k
    exact (((mollifiedCutoffField_smooth d r m ε hε (k+1 : ℝ) J).continuous_iteratedFDeriv
      (m := n) (by simp)).sub (hf.continuous_iteratedFDeriv (m := n) (by simp))).norm.pow 2
      |>.aestronglyMeasurable
  have hd := tendsto_integral_of_dominated_convergence (cutoffTensorMajorant d r n C f)
    hmeas (mollified_cutoff_majorant_integrable d r m ε hε J n hn C)
    (fun k => Eventually.of_forall (fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact cutoffTensorMajorant_bound d r m C hC hb f hf (k+1 : ℝ) (by have := Nat.cast_nonneg (α := ℝ) k; linarith) n hn x))
    (Eventually.of_forall (fun x => show Tendsto (fun k : ℕ =>
      ‖iteratedFDeriv ℝ n (mollifiedCutoffSchwartz d r m ε hε (k+1 : ℝ) (by positivity) J) x -
        iteratedFDeriv ℝ n f x‖^2) atTop (𝓝 (0 : ℝ)) from by
      apply tendsto_const_nhds.congr'
      obtain ⟨N,hN⟩ := exists_nat_gt ‖x‖
      filter_upwards [eventually_ge_atTop N] with k hk
      have hNk : (N : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      rw [mollifiedCutoff_tensor_local d r m ε hε (k+1 : ℝ) (by positivity) J x (by linarith) n]
      simp [f]))
  simpa only [integral_zero] using hd

end NativeWeakJetFaithfulness
end KnotHolonomy.ContractRevision20261117.SourceForward0306
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.NativeWeakJetFaithfulness.cutoffTensorMajorant_bound
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.NativeWeakJetFaithfulness.mollified_cutoff_majorant_integrable
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.NativeWeakJetFaithfulness.mollifiedCutoff_tensor_tail_integral
