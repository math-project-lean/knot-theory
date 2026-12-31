import KnotHolonomy.Dots.Development.ImmersedCobordism.BlowupOffExceptional

/-! # Actual smoothness of blowdown and of its constructed nonexceptional inverse -/
noncomputable section
open Set Function Filter Manifold
open scoped Topology ContDiff Manifold NNReal ComplexConjugate
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.Dots.Development.ImmersedCobordism

/-- The literal blowdown projection is smooth in the proved two-chart atlas. -/
theorem localBlowdown_smooth : ContMDiff 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ localBlowdown := by
  intro x
  rcases localBlowupCharts_cover x with hx | hx
  · have hc := contMDiffAt_of_mem_maximalAtlas northBlowupChart_mem_maximalAtlas hx
    have hp : ContDiff ℝ ∞ (fun v : ℂ × ℂ => (v.2, v.2 * v.1)) :=
      contDiff_snd.prodMk (contDiff_snd.mul contDiff_fst)
    apply ((hp.contMDiff (northBlowupTo x)).comp x hc).congr_of_eventuallyEq
    filter_upwards [northBlowupChart.open_source.mem_nhds hx] with y hy
    exact (congrArg localBlowdown (northBlowupFrom_to y hy)).symm
  · have hc := contMDiffAt_of_mem_maximalAtlas southBlowupChart_mem_maximalAtlas hx
    have hp : ContDiff ℝ ∞ (fun v : ℂ × ℂ => (v.1 * v.2, v.2)) :=
      (contDiff_fst.mul contDiff_snd).prodMk contDiff_snd
    apply ((hp.contMDiff (southBlowupTo x)).comp x hc).congr_of_eventuallyEq
    filter_upwards [southBlowupChart.open_source.mem_nhds hx] with y hy
    exact (congrArg localBlowdown (southBlowupFrom_to y hy)).symm

/-- The piecewise formula is smooth wherever the first coordinate is nonzero. -/
theorem localBlowdownInverse_smoothAt_first (z : ℂ × ℂ) (h0 : z.1 ≠ 0) :
    ContMDiffAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ localBlowdownInverse z := by
  have hp : ContDiffAt ℝ ∞ (fun w : ℂ × ℂ => (w.2 / w.1, w.1)) z :=
    by simpa only [div_eq_mul_inv] using!
      ((contDiffAt_snd (𝕜 := ℝ)).mul ((contDiffAt_fst (𝕜 := ℝ)).inv h0)).prodMk
        (contDiffAt_fst (𝕜 := ℝ))
  apply ((northBlowupFrom_smooth _).comp z hp.contMDiffAt).congr_of_eventuallyEq
  filter_upwards [(isOpen_ne.preimage continuous_fst).mem_nhds h0] with w hw
  exact localBlowdownInverse_eq_north w hw

/-- The two branch formulas agree on the overlap, so the second chart also gives
smoothness at points where the first-coordinate branch changes. -/
theorem localBlowdownInverse_smoothAt_second (z : ℂ × ℂ) (h1 : z.2 ≠ 0) :
    ContMDiffAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ localBlowdownInverse z := by
  have hp : ContDiffAt ℝ ∞ (fun w : ℂ × ℂ => (w.1 / w.2, w.2)) z :=
    by simpa only [div_eq_mul_inv] using!
      ((contDiffAt_fst (𝕜 := ℝ)).mul ((contDiffAt_snd (𝕜 := ℝ)).inv h1)).prodMk
        (contDiffAt_snd (𝕜 := ℝ))
  apply ((southBlowupFrom_smooth _).comp z hp.contMDiffAt).congr_of_eventuallyEq
  filter_upwards [(isOpen_ne.preimage continuous_snd).mem_nhds h1] with w hw
  exact localBlowdownInverse_eq_south w hw

theorem localBlowdownInverse_smoothAt (z : ℂ × ℂ) (hz : z ≠ 0) :
    ContMDiffAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ localBlowdownInverse z := by
  by_cases h0 : z.1 ≠ 0
  · exact localBlowdownInverse_smoothAt_first z h0
  · apply localBlowdownInverse_smoothAt_second
    intro h1
    apply hz
    exact Prod.ext (not_not.mp h0) h1

theorem localBlowdownInverse_smoothOn :
    ContMDiffOn 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ localBlowdownInverse {z : ℂ × ℂ | z ≠ 0} :=
  fun z hz => (localBlowdownInverse_smoothAt z hz).contMDiffWithinAt

end KnotHolonomy.Dots.Development.ImmersedCobordism
