import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.L2Space

noncomputable section
namespace Knot036.Tail

open Filter MeasureTheory
open scoped ENNReal RealInnerProductSpace Topology

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2400000
set_option maxRecDepth 11000

theorem integral_sq_lp {M : Type*} [MeasurableSpace M] {μ : Measure M}
    (F : Lp ℝ 2 μ) : (∫ p, F p ^ 2 ∂μ) = ‖F‖ ^ 2 := by
  calc
    _ = ∫ p, inner ℝ (F p) (F p) ∂μ := by simp only [Real.inner_apply, pow_two]
    _ = inner ℝ F F := (L2.inner_def F F).symm
    _ = _ := real_inner_self_eq_norm_sq F

theorem limit_norm {M J H : Type*} [MeasurableSpace M] [NormedAddCommGroup H]
    (μ : Measure M) (a : J → H) (f : J → M → ℝ)
    (hf : ∀ j, MemLp (f j) 2 μ)
    (hn : ∀ j, ‖(hf j).toLp (f j)‖ = ‖a j‖)
    (hl : ∀ j k, ‖(hf j).toLp (f j) - (hf k).toLp (f k)‖ ≤ ‖a j - a k‖)
    (u : ℕ → J) (x : H) (hx : Tendsto (fun k => a (u k)) atTop (𝓝 x)) :
    ∃ g : M → ℝ, MemLp g 2 μ ∧ (∫ p, g p ^ 2 ∂μ) = ‖x‖ ^ 2 ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧
        ∀ᵐ p ∂μ, Tendsto (fun k => f (u (φ k)) p) atTop (𝓝 (g p)) := by
  let F (k : ℕ) : Lp ℝ 2 μ := (hf (u k)).toLp (f (u k))
  have hCauchy : CauchySeq F := by
    refine Metric.cauchySeq_iff.mpr ?_
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hx.cauchySeq ε hε
    refine ⟨N, fun j hj k hk => ?_⟩
    have hDist : dist (F j) (F k) ≤ dist (a (u j)) (a (u k)) := by
      simpa only [dist_eq_norm, F] using hl (u j) (u k)
    exact hDist.trans_lt (hN j hj k hk)
  obtain ⟨G, hG⟩ := cauchySeq_tendsto_of_complete hCauchy
  have hNorm : ‖G‖ = ‖x‖ := by
    have h : Tendsto (fun k => ‖a (u k)‖) atTop (𝓝 ‖G‖) :=
      hG.norm.congr (fun k => hn (u k))
    exact tendsto_nhds_unique h hx.norm
  obtain ⟨φ, hφ, hPoint⟩ :=
    (tendstoInMeasure_of_tendsto_Lp hG).exists_seq_tendsto_ae
  have hRep : ∀ᵐ p ∂μ, ∀ k : ℕ, F (φ k) p = f (u (φ k)) p :=
    ae_all_iff.mpr (fun k => (hf (u (φ k))).coeFn_toLp)
  refine ⟨(G : M → ℝ), Lp.memLp G, (integral_sq_lp G).trans (congrArg (· ^ 2) hNorm),
    φ, hφ, ?_⟩
  filter_upwards [hPoint, hRep] with p hp he
  exact hp.congr he

theorem norm_hyp {M : Type*} [MeasurableSpace M] {μ : Measure M}
    (f : M → ℝ) (b : ℝ) (hb : 0 ≤ b) (hm : AEStronglyMeasurable f μ)
    (hf : Integrable (fun p => f p ^ 2) μ) (he : (∫ p, f p ^ 2 ∂μ) ≤ b ^ 2) :
    ∃ h : MemLp f 2 μ, ‖h.toLp f‖ ≤ b := by
  have h : MemLp f 2 μ := (memLp_two_iff_integrable_sq hm).2 hf
  refine ⟨h, (sq_le_sq₀ (norm_nonneg _) hb).mp ?_⟩
  calc
    ‖h.toLp f‖ ^ 2 = ∫ p, (h.toLp f) p ^ 2 ∂μ := (integral_sq_lp (h.toLp f)).symm
    _ = ∫ p, f p ^ 2 ∂μ := by
      apply integral_congr_ae
      filter_upwards [h.coeFn_toLp] with p hp
      rw [hp]
    _ ≤ b ^ 2 := he

#print axioms integral_sq_lp
#print axioms limit_norm
#print axioms norm_hyp

end Knot036.Tail
end
