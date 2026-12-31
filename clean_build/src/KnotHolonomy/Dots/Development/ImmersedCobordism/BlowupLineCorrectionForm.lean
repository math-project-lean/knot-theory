import KnotHolonomy.Dots.Development.ImmersedCobordism.BlowupCompactFormSmoothness

/-! # A genuine smooth correction one-form on the entire blow-up -/
noncomputable section
open Set Function Filter Manifold
open scoped Topology ContDiff Manifold
set_option maxHeartbeats 1200000
namespace KnotHolonomy.Dots.Development.ImmersedCobordism

def blowupLineCorrection (b : ℝ) (x : LocalBlowup) :
    TangentSpace 𝓘(ℝ, ℂ × ℂ) x →L[ℝ] ℝ :=
  (2 * Real.pi * (localBlowupCutoff b x + 1)) • localBlowupAngularForm x

theorem blowupLineCorrection_near (b : ℝ) (hb : 0 < b) (x : LocalBlowup)
    (hx : blowupPhysicalRadiusSq x ≤ b / 2) : blowupLineCorrection b x = 0 := by
  unfold blowupLineCorrection localBlowupCutoff
  rw [blowupRadialCutoff_near_zero b _ hb hx]
  simp

def blowupLineCorrectionChart (b : ℝ) (φ : (ℂ × ℂ) → LocalBlowup) (v : ℂ × ℂ) :
    (ℂ × ℂ) →L[ℝ] ℝ :=
  (blowupLineCorrection b (φ v)).comp (localBlowupChartTangent φ v)

theorem blowupLineCorrectionChart_eq (b : ℝ) (φ : (ℂ × ℂ) → LocalBlowup) (v : ℂ × ℂ) :
    blowupLineCorrectionChart b φ v =
      (2 * Real.pi * (localBlowupCutoff b (φ v) + 1)) • localBlowupAngularChart φ v := rfl

theorem blowupLineCorrectionChart_smoothAt_near (b : ℝ) (hb : 0 < b)
    (φ : (ℂ × ℂ) → LocalBlowup) (v : ℂ × ℂ) (hφ : Continuous φ)
    (hv : blowupPhysicalRadiusSq (φ v) < b / 2) :
    ContDiffAt ℝ ∞ (blowupLineCorrectionChart b φ) v := by
  apply (contDiffAt_const (c := (0 : (ℂ × ℂ) →L[ℝ] ℝ))).congr_of_eventuallyEq
  filter_upwards [(isOpen_lt (blowupPhysicalRadiusSq_smooth.continuous.comp hφ)
    continuous_const).mem_nhds hv] with w hw
  unfold blowupLineCorrectionChart
  rw [blowupLineCorrection_near b hb _ hw.le]
  rfl

theorem blowupLineCorrectionChart_smoothAt_offzero (b : ℝ)
    (φ : (ℂ × ℂ) → LocalBlowup) (v : ℂ × ℂ)
    (hφ : ContMDiff 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ φ)
    (hη : ContDiffAt ℝ ∞ (localBlowupAngularChart φ) v) :
    ContDiffAt ℝ ∞ (blowupLineCorrectionChart b φ) v := by
  have hc : ContDiff ℝ ∞ (localBlowupCutoff b ∘ φ) :=
    ((localBlowupCutoff_smooth b).comp hφ).contDiff
  have he : blowupLineCorrectionChart b φ = fun w =>
      (2 * Real.pi * ((localBlowupCutoff b ∘ φ) w + 1)) • localBlowupAngularChart φ w := rfl
  rw [he]
  exact (contDiffAt_const.mul (hc.contDiffAt.add contDiffAt_const)).smul hη

theorem blowupLineCorrectionChart_north_smooth (b : ℝ) (hb : 0 < b) :
    ContDiff ℝ ∞ (blowupLineCorrectionChart b northBlowupFrom) := by
  apply contDiff_iff_contDiffAt.mpr
  intro v
  by_cases hu : v.2 = 0
  · apply blowupLineCorrectionChart_smoothAt_near b hb northBlowupFrom v
      northBlowupFrom_smooth.continuous
    rw [blowupPhysicalRadiusSq_eq, northBlowupFrom_physical_radius_sq, hu]
    simp only [map_zero, mul_zero]
    linarith
  · exact blowupLineCorrectionChart_smoothAt_offzero b northBlowupFrom v northBlowupFrom_smooth
      (localBlowupAngularChart_north_smoothAt v hu)

theorem blowupLineCorrectionChart_south_smooth (b : ℝ) (hb : 0 < b) :
    ContDiff ℝ ∞ (blowupLineCorrectionChart b southBlowupFrom) := by
  apply contDiff_iff_contDiffAt.mpr
  intro v
  by_cases hu : v.2 = 0
  · apply blowupLineCorrectionChart_smoothAt_near b hb southBlowupFrom v
      southBlowupFrom_smooth.continuous
    rw [blowupPhysicalRadiusSq_eq, southBlowupFrom_physical_radius_sq, hu]
    simp only [map_zero, mul_zero]
    linarith
  · exact blowupLineCorrectionChart_smoothAt_offzero b southBlowupFrom v southBlowupFrom_smooth
      (localBlowupAngularChart_south_smoothAt v hu)

end KnotHolonomy.Dots.Development.ImmersedCobordism
