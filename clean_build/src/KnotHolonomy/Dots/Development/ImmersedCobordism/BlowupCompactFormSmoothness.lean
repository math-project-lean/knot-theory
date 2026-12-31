import KnotHolonomy.Dots.Development.ImmersedCobordism.BlowupCompactFormCharts

/-! # Smooth extension across the actual zero fiber

Both actual covering-chart pullbacks are proved smooth as normed-space-valued
alternating maps. Near the zero fiber the singular angular term vanishes on
an actual neighborhood, and the field equals the smooth negative base form.
-/
noncomputable section
open Set Function Filter Manifold
open scoped Topology ContDiff Manifold
set_option maxHeartbeats 1200000
namespace KnotHolonomy.Dots.Development.ImmersedCobordism

theorem localBlowupCompactTwoForm_chart_smoothAt_offzero (b : ℝ)
    (φ : (ℂ × ℂ) → LocalBlowup) (v : ℂ × ℂ)
    (hφ : ContMDiff 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ φ)
    (hη : ContDiffAt ℝ ∞ (localBlowupAngularChart φ) v)
    (hΩ : ContDiffAt ℝ ∞ (localBlowupTwoFormChart localBlowupBaseAreaForm φ) v) :
    ContDiffAt ℝ ∞ (localBlowupTwoFormChart (localBlowupCompactTwoForm b) φ) v := by
  have hc : ContDiff ℝ ∞ (localBlowupCutoff b ∘ φ) := ((localBlowupCutoff_smooth b).comp hφ).contDiff
  have hd : ContDiff ℝ ∞ (fderiv ℝ (localBlowupCutoff b ∘ φ)) := hc.fderiv_right (by simp)
  have he : localBlowupTwoFormChart (localBlowupCompactTwoForm b) φ =
      fun w : ℂ × ℂ => realCovectorWedge (fderiv ℝ (localBlowupCutoff b ∘ φ) w)
        (localBlowupAngularChart φ w) +
          (localBlowupCutoff b ∘ φ) w • localBlowupTwoFormChart localBlowupBaseAreaForm φ w :=
    funext (fun w => localBlowupCompactTwoForm_chart b φ w ((hφ w).mdifferentiableAt (by simp)))
  rw [he]
  exact (realCovectorWedge_contDiffAt _ _ v hd.contDiffAt hη).add (hc.contDiffAt.smul hΩ)

theorem localBlowupCompactTwoForm_chart_smoothAt_near (b : ℝ) (hb : 0 < b)
    (φ : (ℂ × ℂ) → LocalBlowup) (v : ℂ × ℂ) (hφ : Continuous φ)
    (hΩ : ContDiffAt ℝ ∞ (localBlowupTwoFormChart localBlowupBaseAreaForm φ) v)
    (hv : blowupPhysicalRadiusSq (φ v) < b / 2) :
    ContDiffAt ℝ ∞ (localBlowupTwoFormChart (localBlowupCompactTwoForm b) φ) v := by
  apply hΩ.neg.congr_of_eventuallyEq
  filter_upwards [(isOpen_lt (blowupPhysicalRadiusSq_smooth.continuous.comp hφ)
    continuous_const).mem_nhds hv] with w hw
  unfold localBlowupTwoFormChart
  rw [localBlowupCompactTwoForm_near_exceptional b hb _ hw]
  rfl

/-- The entire actual north-chart pullback is smooth, including the whole zero fiber. -/
theorem localBlowupCompactTwoForm_north_smooth (b : ℝ) (hb : 0 < b) :
    ContDiff ℝ ∞ (localBlowupTwoFormChart (localBlowupCompactTwoForm b) northBlowupFrom) := by
  apply contDiff_iff_contDiffAt.mpr
  intro v
  by_cases hu : v.2 = 0
  · apply localBlowupCompactTwoForm_chart_smoothAt_near b hb northBlowupFrom v northBlowupFrom_smooth.continuous
      localBlowupBaseAreaChart_north_smooth.contDiffAt
    rw [blowupPhysicalRadiusSq_eq, northBlowupFrom_physical_radius_sq, hu]
    simp only [map_zero, mul_zero]
    linarith
  · exact localBlowupCompactTwoForm_chart_smoothAt_offzero b northBlowupFrom v northBlowupFrom_smooth
      (localBlowupAngularChart_north_smoothAt v hu) localBlowupBaseAreaChart_north_smooth.contDiffAt

/-- The entire actual south-chart pullback is smooth with the retained chart orientation. -/
theorem localBlowupCompactTwoForm_south_smooth (b : ℝ) (hb : 0 < b) :
    ContDiff ℝ ∞ (localBlowupTwoFormChart (localBlowupCompactTwoForm b) southBlowupFrom) := by
  apply contDiff_iff_contDiffAt.mpr
  intro v
  by_cases hu : v.2 = 0
  · apply localBlowupCompactTwoForm_chart_smoothAt_near b hb southBlowupFrom v southBlowupFrom_smooth.continuous
      localBlowupBaseAreaChart_south_smooth.contDiffAt
    rw [blowupPhysicalRadiusSq_eq, southBlowupFrom_physical_radius_sq, hu]
    simp only [map_zero, mul_zero]
    linarith
  · exact localBlowupCompactTwoForm_chart_smoothAt_offzero b southBlowupFrom v southBlowupFrom_smooth
      (localBlowupAngularChart_south_smoothAt v hu) localBlowupBaseAreaChart_south_smooth.contDiffAt

end KnotHolonomy.Dots.Development.ImmersedCobordism
