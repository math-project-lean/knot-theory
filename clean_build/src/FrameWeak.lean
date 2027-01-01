import WholeColumns
import Mathlib.MeasureTheory.Integral.DominatedConvergence

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 650000

open Set Filter Topology MeasureTheory ContinuousLinearMap
open scoped Topology RealInnerProductSpace InnerProductSpace

namespace Knot036.ShortIndex

variable {α σ H : Type*} [MeasurableSpace α]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

theorem frame_weak
    (μ : Measure α) (j : H →ₗᵢ[ℝ] Lp ℝ 2 μ) (a : σ → H) (ha : DenseRange a)
    (v : ℝ → α → H) (V : ℝ → Lp ℝ 2 μ →L[ℝ] H) {T M : ℝ}
    (hT : 0 < T) (hM : 0 ≤ M) (hV : ∀ t ∈ Ioc 0 T, ‖V t‖ ≤ M)
    (hm : ∀ t ∈ Ioc 0 T, MemLp (v t) 2 μ)
    (he : ∀ t, ∀ ht : t ∈ Ioc 0 T, V t = whole μ (v t) (hm t ht))
    (h0 : adjoint (V 0) = j.toContinuousLinearMap)
    (hi : ∀ i, ∃ g : α → ℝ, MemLp g 2 μ ∧
      (∀ t ∈ Ioc 0 T, ∀ᵐ p ∂μ, |⟪v t p, a i⟫_ℝ| ≤ g p) ∧
      (∀ᵐ p ∂μ, Tendsto (fun t => ⟪v t p, a i⟫_ℝ) (𝓝[>] 0) (𝓝 ((j (a i)) p))))
    (x : Lp ℝ 2 μ) (y : H) :
    Tendsto (fun t => ⟪V t x, y⟫_ℝ) (𝓝[>] 0) (𝓝 ⟪V 0 x, y⟫_ℝ) := by
  have hNear : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioc 0 T := by
    filter_upwards [show ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t from self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hT)] with t ht₀ htT
    exact ⟨ht₀, (show t < T from htT).le⟩
  let idL : Lp ℝ 2 μ →ₗᵢ[ℝ] Lp ℝ 2 μ := LinearIsometry.id
  have hSample (i : σ) :
      Tendsto (fun t => ⟪V t x, a i⟫_ℝ) (𝓝[>] 0) (𝓝 ⟪V 0 x, a i⟫_ℝ) := by
    obtain ⟨g, hg, hBound, hPoint⟩ := hi i
    let F (t : ℝ) (p : α) := x p * ⟪v t p, a i⟫_ℝ
    let B (p : α) := ‖x p‖ * ‖g p‖
    have hBi : Integrable B μ := by
      have hgx : Integrable (fun p => x p • g p) μ := columnMap_integrable idL hg x
      simpa only [B, norm_smul] using hgx.norm
    have hMeas : ∀ᶠ t in 𝓝[>] (0 : ℝ), AEStronglyMeasurable (F t) μ := by
      filter_upwards [hNear] with t ht
      have hCoeff : MemLp (fun p => ⟪v t p, a i⟫_ℝ) 2 μ := by
        simpa only [innerSL_apply_apply, real_inner_comm (a i)] using
          (hm t ht).continuousLinearMap_comp (innerSL ℝ (a i))
      exact (Lp.memLp x).aestronglyMeasurable.mul hCoeff.aestronglyMeasurable
    have hDom : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ᵐ p ∂μ, ‖F t p‖ ≤ B p := by
      filter_upwards [hNear] with t ht
      filter_upwards [hBound t ht] with p hp
      change ‖x p * ⟪v t p, a i⟫_ℝ‖ ≤ ‖x p‖ * ‖g p‖
      rw [norm_mul, Real.norm_eq_abs (⟪v t p, a i⟫_ℝ)]
      exact mul_le_mul_of_nonneg_left
        (hp.trans (by simpa only [Real.norm_eq_abs] using le_abs_self (g p))) (norm_nonneg _)
    have hLim : ∀ᵐ p ∂μ, Tendsto (fun t => F t p) (𝓝[>] (0 : ℝ))
        (𝓝 (x p * (j (a i)) p)) := by
      filter_upwards [hPoint] with p hp
      exact tendsto_const_nhds.mul hp
    have hd := tendsto_integral_filter_of_dominated_convergence B hMeas hDom hBi hLim
    have hRead : (fun t => ∫ p, F t p ∂μ) =ᶠ[𝓝[>] (0 : ℝ)] fun t => ⟪V t x, a i⟫_ℝ := by
      filter_upwards [hNear] with t ht
      rw [he t ht]
      exact (columnMap_inner idL (v t) (hm t ht) x (a i)).symm
    have hReadZero : ⟪V 0 x, a i⟫_ℝ = ∫ p, x p * (j (a i)) p ∂μ := by
      calc
        _ = ⟪x, adjoint (V 0) (a i)⟫_ℝ := (adjoint_inner_right (V 0) x (a i)).symm
        _ = ⟪x, j (a i)⟫_ℝ :=
          congrArg (fun A : H →L[ℝ] Lp ℝ 2 μ => ⟪x, A (a i)⟫_ℝ) h0
        _ = _ := by simp only [L2.inner_def, Real.inner_apply]
    rw [hReadZero]
    exact hd.congr' hRead
  let C := (M + ‖V 0‖) * ‖x‖
  have hC : 0 ≤ C := mul_nonneg (add_nonneg hM (norm_nonneg _)) (norm_nonneg _)
  have hNorm (t : ℝ) (ht : t ∈ Ioc 0 T) : ‖V t x - V 0 x‖ ≤ C := by
    calc
      _ ≤ ‖V t x‖ + ‖V 0 x‖ := norm_sub_le _ _
      _ ≤ M * ‖x‖ + ‖V 0‖ * ‖x‖ :=
        add_le_add (((V t).le_opNorm x).trans (mul_le_mul_of_nonneg_right (hV t ht) (norm_nonneg _)))
          ((V 0).le_opNorm x)
      _ = C := (add_mul _ _ _).symm
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hDen : 0 < C + 1 := add_pos_of_nonneg_of_pos hC zero_lt_one
  let δ := (ε / 2) / (C + 1)
  obtain ⟨i, hClose⟩ := Metric.denseRange_iff.mp ha y δ (div_pos (half_pos hε) hDen)
  rw [dist_eq_norm_sub] at hClose
  have hApprox : C * ‖y - a i‖ < ε / 2 := by
    calc
      _ ≤ (C + 1) * ‖y - a i‖ :=
        mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _)
      _ < (C + 1) * δ := mul_lt_mul_of_pos_left hClose hDen
      _ = ε / 2 := (mul_comm _ _).trans (div_mul_cancel₀ _ hDen.ne')
  filter_upwards [hNear, Metric.tendsto_nhds.mp (hSample i) (ε / 2) (half_pos hε)] with t ht hAt
  have hSampleBound : |⟪V t x - V 0 x, a i⟫_ℝ| < ε / 2 := by
    simpa only [Real.dist_eq, inner_sub_left] using hAt
  have hError : |⟪V t x - V 0 x, y - a i⟫_ℝ| < ε / 2 :=
    ((abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right (hNorm t ht) (norm_nonneg _))).trans_lt hApprox
  have hSplit : ⟪V t x, y⟫_ℝ - ⟪V 0 x, y⟫_ℝ =
      ⟪V t x - V 0 x, y - a i⟫_ℝ + ⟪V t x - V 0 x, a i⟫_ℝ := by
    rw [inner_sub_right, sub_add_cancel, inner_sub_left]
  rw [Real.dist_eq, hSplit]
  exact (abs_add_le _ _).trans_lt (by linarith only [hError, hSampleBound])

#print axioms frame_weak
end Knot036.ShortIndex
