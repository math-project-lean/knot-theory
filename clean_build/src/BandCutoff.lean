import KnotHolonomy.ContractRevision20261030.ActualElectricCutoffTime
import Mathlib.Analysis.Calculus.BumpFunction.Normed
set_option debug.skipKernelTC false
set_option Elab.async false
set_option maxHeartbeats 1400000

noncomputable section
open Set Function
open scoped ContDiff
set_option autoImplicit false

namespace Knot036.Bands

theorem exists_scaled_cutoff :
    ∃ K : ℝ, 0 < K ∧ ∀ a L : ℝ, 0 < L → ∃ χ : ℝ → ℝ,
      ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ Icc a (a + 3*L) ∧
      (∀ t, |χ t| ≤ 1) ∧ (∀ t ∈ Icc (a+L) (a+2*L), χ t = 1) ∧
      (∀ t, |deriv χ t| ≤ K/L) := by
  let b : ContDiffBump (0 : ℝ) := ⟨1/2, 3/2, by norm_num, by norm_num⟩
  have hSmooth : ContDiff ℝ ∞ (b : ℝ → ℝ) := b.contDiff
  have hCompact : HasCompactSupport (b : ℝ → ℝ) := b.hasCompactSupport
  obtain ⟨C, hC⟩ := hCompact.deriv.exists_bound_of_continuous
    (hSmooth.continuous_deriv (by simp))
  refine ⟨max 1 C, zero_lt_one.trans_le (le_max_left 1 C), ?_⟩
  intro a L hL
  let u : ℝ → ℝ := fun t => (t-a)/L - 3/2
  let χ : ℝ → ℝ := fun t => b (u t)
  have hu : ContDiff ℝ ∞ u :=
    ((contDiff_id.sub contDiff_const).div_const L).sub contDiff_const
  have hχ : ContDiff ℝ ∞ χ := hSmooth.comp hu
  have hSupport : tsupport χ ⊆ Icc a (a + 3*L) := by
    apply closure_minimal _ isClosed_Icc
    intro t ht
    have hAt : χ t ≠ 0 := ht
    have hBump : u t ∈ tsupport (b : ℝ → ℝ) := subset_closure hAt
    rw [b.tsupport_eq] at hBump
    have hAbs : |(t-a)/L - 3/2| ≤ (3/2 : ℝ) := by
      simpa only [Metric.mem_closedBall, Real.dist_eq, sub_zero, b, u] using hBump
    obtain ⟨lo, hi⟩ := abs_le.mp hAbs
    have hLower : (0 : ℝ) ≤ (t-a)/L := by linarith only [lo]
    have hUpper : (t-a)/L ≤ 3 := by linarith only [hi]
    exact ⟨by linarith only [(le_div_iff₀ hL).mp hLower],
      by linarith only [(div_le_iff₀ hL).mp hUpper]⟩
  have hχCompact : HasCompactSupport χ :=
    isCompact_Icc.of_isClosed_subset isClosed_closure hSupport
  refine ⟨χ, hχ, hχCompact, hSupport, ?_, ?_, ?_⟩
  · intro t
    change |b (u t)| ≤ 1
    rw [abs_of_nonneg b.nonneg]
    exact b.le_one
  · intro t ht
    change b (u t) = 1
    apply b.one_of_mem_closedBall
    change dist (u t) 0 ≤ (1/2 : ℝ)
    rw [Real.dist_eq, sub_zero]
    have hlo : (1 : ℝ) ≤ (t-a)/L :=
      (le_div_iff₀ hL).mpr (by linarith only [ht.1])
    have hhi : (t-a)/L ≤ (2 : ℝ) :=
      (div_le_iff₀ hL).mpr (by linarith only [ht.2])
    change |(t-a)/L - 3/2| ≤ (1/2 : ℝ)
    exact abs_le.mpr ⟨by linarith only [hlo], by linarith only [hhi]⟩
  · intro t
    have huDeriv : HasDerivAt u (1/L) t :=
      (((hasDerivAt_id t).sub_const a).div_const L).sub_const (3/2)
    have hbDeriv := (hSmooth.differentiable (by simp) (u t)).hasDerivAt
    have hDerivative : deriv χ t = deriv (b : ℝ → ℝ) (u t) / L := by
      simpa only [χ, Function.comp_def, div_eq_mul_inv, one_mul] using
        (hbDeriv.comp t huDeriv).deriv
    have hBound : |deriv (b : ℝ → ℝ) (u t)| ≤ C := by
      simpa only [Real.norm_eq_abs] using hC (u t)
    calc
      |deriv χ t| = |deriv (b : ℝ → ℝ) (u t)| / L := by
        rw [hDerivative, abs_div, abs_of_pos hL]
      _ ≤ max 1 C / L :=
        div_le_div_of_nonneg_right (hBound.trans (le_max_right 1 C)) hL.le

#print axioms exists_scaled_cutoff

end Knot036.Bands
end
