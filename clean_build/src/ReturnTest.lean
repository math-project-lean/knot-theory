import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Abel

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option maxHeartbeats 800000

open Filter Topology
open scoped Topology InnerProductSpace

namespace Knot036.ShortIndex

variable {σ H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private theorem scaled_bound (v : ℝ → H) (M : ℝ)
    (hb : ∀ᶠ s in 𝓝[>] (0 : ℝ), ‖v s‖ ≤ M / s) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), ‖s • v s‖ ≤ M := by
  have hPos : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < s := self_mem_nhdsWithin
  filter_upwards [hPos, hb] with s hs hvs
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs]
  calc
    s * ‖v s‖ ≤ s * (M / s) := mul_le_mul_of_nonneg_left hvs hs.le
    _ = M := (mul_comm _ _).trans (div_mul_cancel₀ _ hs.ne')

variable (a : σ → H) (ha : DenseRange a) (v : ℝ → H) (M : ℝ) (hM : 0 ≤ M)
  (hb : ∀ᶠ s in 𝓝[>] (0 : ℝ), ‖v s‖ ≤ M / s)
  (hw : ∀ i, ∃ c : ℝ, Tendsto (fun s => inner ℝ (v s) (a i)) (𝓝[>] (0 : ℝ)) (𝓝 c))

include ha hM hb hw

theorem scaled_weak (x : H) :
    Tendsto (fun s => inner ℝ (s • v s) x) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hId : Tendsto (fun s : ℝ => s) (𝓝[>] (0 : ℝ)) (𝓝 0) := nhdsWithin_le_nhds
  have hSample (i : σ) :
      Tendsto (fun s => inner ℝ (s • v s) (a i)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    obtain ⟨c, hLim⟩ := hw i
    simpa only [real_inner_smul_left, zero_mul] using hId.mul hLim
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hDen : 0 < M + 1 := add_pos_of_nonneg_of_pos hM zero_lt_one
  let δ := (ε / 2) / (M + 1)
  obtain ⟨i, hClose⟩ := Metric.denseRange_iff.mp ha x δ (div_pos (half_pos hε) hDen)
  rw [dist_eq_norm_sub] at hClose
  have hApprox : M * ‖x - a i‖ < ε / 2 := calc
    M * ‖x - a i‖ ≤ (M + 1) * ‖x - a i‖ :=
      mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _)
    _ < (M + 1) * δ := mul_lt_mul_of_pos_left hClose hDen
    _ = ε / 2 := (mul_comm _ _).trans (div_mul_cancel₀ _ hDen.ne')
  filter_upwards [scaled_bound v M hb,
    Metric.tendsto_nhds.mp (hSample i) (ε / 2) (half_pos hε)] with s hs hsamp
  have hSampleBound : |inner ℝ (s • v s) (a i)| < ε / 2 := by
    simpa only [Real.dist_eq, sub_zero] using hsamp
  have hError : |inner ℝ (s • v s) (x - a i)| < ε / 2 :=
    ((abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right hs (norm_nonneg _))).trans_lt hApprox
  have hSplit : inner ℝ (s • v s) x =
      inner ℝ (s • v s) (x - a i) + inner ℝ (s • v s) (a i) := by
    rw [inner_sub_right, sub_add_cancel]
  rw [Real.dist_eq, sub_zero, hSplit]
  exact (abs_add_le _ _).trans_lt (by linarith only [hError, hSampleBound])

theorem return_test (t : ℝ) (hd : DifferentiableAt ℝ v t) (c : ℝ)
    (hc : Tendsto (fun s => inner ℝ (v s) (v t)) (𝓝[>] (0 : ℝ)) (𝓝 c)) :
    Tendsto (fun s => inner ℝ (v s) (v (t - s))) (𝓝[>] (0 : ℝ)) (𝓝 c) := by
  let q : ℝ → H := fun s => s⁻¹ • (v (t - s) - v t)
  let q₀ := -deriv v t
  have hv : HasDerivAt v (deriv v t) (t - 0) := by
    simpa only [sub_zero] using hd.hasDerivAt
  have hQ : Tendsto q (𝓝[>] (0 : ℝ)) (𝓝 q₀) := by
    simpa only [q, q₀, zero_add, sub_zero] using
      (hv.comp_const_sub t 0).tendsto_slope_zero_right
  have hNorm : Tendsto (fun s => ‖q s - q₀‖) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa only [dist_eq_norm] using tendsto_iff_dist_tendsto_zero.mp hQ
  have hSize : Tendsto (fun s => M * ‖q s - q₀‖) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_const_nhds (x := M)).mul hNorm
  have hErr : Tendsto (fun s => inner ℝ (s • v s) (q s - q₀))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [scaled_bound v M hb, Metric.tendsto_nhds.mp hSize ε hε] with s hs herr
    rw [Real.dist_eq, sub_zero]
    have hSmall : M * ‖q s - q₀‖ < ε :=
      (le_abs_self _).trans_lt (by simpa only [Real.dist_eq, sub_zero] using herr)
    exact ((abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right hs (norm_nonneg _))).trans_lt hSmall
  have hWeak := scaled_weak a ha v M hM hb hw q₀
  have hSum : Tendsto (fun s => inner ℝ (s • v s) q₀ + inner ℝ (s • v s) (q s - q₀))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa only [zero_add] using hWeak.add hErr
  have hDelta : Tendsto (fun s => inner ℝ (s • v s) (q s)) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    hSum.congr' (Eventually.of_forall (fun s => by rw [inner_sub_right] <;> abel))
  have hLim : Tendsto (fun s => inner ℝ (v s) (v t) + inner ℝ (s • v s) (q s))
      (𝓝[>] (0 : ℝ)) (𝓝 c) := by
    simpa only [add_zero] using hc.add hDelta
  have hPos : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < s := self_mem_nhdsWithin
  apply hLim.congr'
  filter_upwards [hPos] with s hs
  dsimp only [q]
  rw [real_inner_smul_left, real_inner_smul_right, ← mul_assoc, mul_inv_cancel₀ hs.ne',
    one_mul, inner_sub_right] <;> abel

#print axioms scaled_weak
#print axioms return_test

end Knot036.ShortIndex
