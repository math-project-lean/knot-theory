import LimitNorm036
import Mathlib.Analysis.Real.Sqrt

noncomputable section
namespace Knot036.Tail

open Filter MeasureTheory
open scoped ENNReal Topology

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2400000
set_option maxRecDepth 11000

theorem limit_density {M J H : Type*} [MeasurableSpace M] [AddCommGroup J] [Module ℝ J]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    (μ : Measure M) (a : J →ₗ[ℝ] H) (e : J → M → ℝ)
    (hi : ∀ j, Integrable (e j) μ) (hp : ∀ j p, 0 ≤ e j p)
    (hn : ∀ j, ‖a j‖ ^ 2 = ∫ p, e j p ∂μ)
    (hl : ∀ j k p, (Real.sqrt (e j p) - Real.sqrt (e k p)) ^ 2 ≤ e (j - k) p)
    (u : ℕ → J) (x : H) (hx : Tendsto (fun k => a (u k)) atTop (𝓝 x)) :
    ∃ g : M → ℝ, Integrable g μ ∧ (∀ p, 0 ≤ g p) ∧ (∫ p, g p ∂μ) = ‖x‖ ^ 2 ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧
        ∀ᵐ p ∂μ, Tendsto (fun k => e (u (φ k)) p) atTop (𝓝 (g p)) := by
  let f (j : J) (p : M) := Real.sqrt (e j p)
  have hSq (j : J) (p : M) : f j p ^ 2 = e j p := Real.sq_sqrt (hp j p)
  have hf (j : J) : MemLp (f j) 2 μ := by
    have hm : AEStronglyMeasurable (f j) μ :=
      Real.continuous_sqrt.comp_aestronglyMeasurable (hi j).aestronglyMeasurable
    exact (memLp_two_iff_integrable_sq hm).2 (by simpa only [hSq] using hi j)
  let F (j : J) : Lp ℝ 2 μ := (hf j).toLp (f j)
  have hNorm (j : J) : ‖F j‖ = ‖a j‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1
    calc
      ‖F j‖ ^ 2 = ∫ p, F j p ^ 2 ∂μ := (integral_sq_lp (F j)).symm
      _ = ∫ p, e j p ∂μ := by
        apply integral_congr_ae
        filter_upwards [(hf j).coeFn_toLp] with p hj
        exact (congrArg (· ^ 2) hj).trans (hSq j p)
      _ = ‖a j‖ ^ 2 := (hn j).symm
  have hDiff (j k : J) : ‖F j - F k‖ ≤ ‖a j - a k‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1
    rw [← map_sub a j k]
    let G : Lp ℝ 2 μ := F j - F k
    change ‖G‖ ^ 2 ≤ ‖a (j - k)‖ ^ 2
    have hG : Integrable (fun p => G p ^ 2) μ :=
      (memLp_two_iff_integrable_sq (Lp.aestronglyMeasurable G)).1 (Lp.memLp G)
    calc
      ‖G‖ ^ 2 = ∫ p, G p ^ 2 ∂μ := (integral_sq_lp G).symm
      _ ≤ ∫ p, e (j - k) p ∂μ := by
        refine integral_mono_ae hG (hi (j - k)) ?_
        filter_upwards [Lp.coeFn_sub (F j) (F k), (hf j).coeFn_toLp, (hf k).coeFn_toLp]
          with p hsub hj hk
        change G p = F j p - F k p at hsub
        change F j p = f j p at hj
        change F k p = f k p at hk
        change G p ^ 2 ≤ e (j - k) p
        rw [hsub, hj, hk]
        exact hl j k p
      _ = ‖a (j - k)‖ ^ 2 := (hn (j - k)).symm
  obtain ⟨g, hg, hgInt, φ, hφ, hPoint⟩ := limit_norm μ a f hf hNorm hDiff u x hx
  have hgSq : Integrable (fun p => g p ^ 2) μ :=
    (memLp_two_iff_integrable_sq hg.aestronglyMeasurable).1 hg
  refine ⟨(fun p => g p ^ 2), hgSq, fun p => sq_nonneg (g p), hgInt, φ, hφ, ?_⟩
  filter_upwards [hPoint] with p hAt
  exact (hAt.pow 2).congr (fun k => hSq (u (φ k)) p)

#print axioms limit_density

end Knot036.Tail
end
