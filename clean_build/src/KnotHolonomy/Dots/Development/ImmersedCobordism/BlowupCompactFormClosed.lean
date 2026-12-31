import KnotHolonomy.Dots.Development.ImmersedCobordism.BlowupCompactFormSmoothness
import KnotHolonomy.Dots.Development.ImmersedCobordism.BlowupBaseAreaClosed
import KnotHolonomy.Dots.Development.ImmersedCobordism.RealCovectorExteriorProduct

/-! # Closedness of the actual smooth compact form in both covering charts -/
noncomputable section
open Set Function Filter Manifold
open scoped Topology ContDiff Manifold
set_option maxHeartbeats 1200000
namespace KnotHolonomy.Dots.Development.ImmersedCobordism

def localBlowupCompactPrimitiveChart (b : ℝ) (φ : (ℂ × ℂ) → LocalBlowup) (v : ℂ × ℂ) :
    (ℂ × ℂ) [⋀^Fin 1]→L[ℝ] ℝ :=
  localBlowupCutoff b (φ v) • localBlowupAngularOneChart φ v

theorem localBlowupCompactPrimitiveChart_smoothAt (b : ℝ) (φ : (ℂ × ℂ) → LocalBlowup) (v : ℂ × ℂ)
    (hφ : ContMDiff 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ φ)
    (hη : ContDiffAt ℝ ∞ (localBlowupAngularChart φ) v) :
    ContDiffAt ℝ ∞ (localBlowupCompactPrimitiveChart b φ) v := by
  have hc : ContDiff ℝ ∞ (localBlowupCutoff b ∘ φ) := ((localBlowupCutoff_smooth b).comp hφ).contDiff
  have ha : ContDiffAt ℝ ∞ (localBlowupAngularOneChart φ) v :=
    (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := ℂ × ℂ) (F := ℝ) (0 : Fin 1)).toContinuousLinearEquiv.contDiff.contDiffAt.comp v hη
  exact hc.contDiffAt.smul ha

theorem localBlowupCompactPrimitiveChart_extDeriv (b : ℝ) (φ : (ℂ × ℂ) → LocalBlowup) (v : ℂ × ℂ)
    (hφ : ContMDiff 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ φ)
    (hη : ContDiffAt ℝ ∞ (localBlowupAngularChart φ) v)
    (hdη : extDeriv (localBlowupAngularOneChart φ) v = localBlowupTwoFormChart localBlowupBaseAreaForm φ v) :
    extDeriv (localBlowupCompactPrimitiveChart b φ) v =
      localBlowupTwoFormChart (localBlowupCompactTwoForm b) φ v := by
  have hc : ContDiff ℝ ∞ (localBlowupCutoff b ∘ φ) := ((localBlowupCutoff_smooth b).comp hφ).contDiff
  have he := extDeriv_scalar_covector (localBlowupCutoff b ∘ φ) (localBlowupAngularChart φ) v
    (hc.differentiable (by simp) v) (hη.differentiableAt (by simp))
  change extDeriv (localBlowupCompactPrimitiveChart b φ) v =
    realCovectorWedge (fderiv ℝ (localBlowupCutoff b ∘ φ) v) (localBlowupAngularChart φ v) +
      localBlowupCutoff b (φ v) • extDeriv (localBlowupAngularOneChart φ) v at he
  rw [hdη] at he
  rw [localBlowupCompactTwoForm_chart b φ v ((hφ v).mdifferentiableAt (by simp))]
  exact he

theorem localBlowupCompactTwoForm_chart_closed_offzero (b : ℝ) (φ : (ℂ × ℂ) → LocalBlowup) (v : ℂ × ℂ)
    (hu : v.2 ≠ 0) (hφ : ContMDiff 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ φ)
    (hη : ∀ w : ℂ × ℂ, w.2 ≠ 0 → ContDiffAt ℝ ∞ (localBlowupAngularChart φ) w)
    (hdη : ∀ w : ℂ × ℂ, w.2 ≠ 0 → extDeriv (localBlowupAngularOneChart φ) w =
      localBlowupTwoFormChart localBlowupBaseAreaForm φ w) :
    extDeriv (localBlowupTwoFormChart (localBlowupCompactTwoForm b) φ) v = 0 := by
  have he : localBlowupTwoFormChart (localBlowupCompactTwoForm b) φ =ᶠ[𝓝 v]
      extDeriv (localBlowupCompactPrimitiveChart b φ) := by
    filter_upwards [(isOpen_ne.preimage continuous_snd).mem_nhds hu] with w hw
    exact (localBlowupCompactPrimitiveChart_extDeriv b φ w hφ (hη w hw) (hdη w hw)).symm
  rw [he.extDeriv_eq]
  exact extDeriv_extDeriv_apply (localBlowupCompactPrimitiveChart_smoothAt b φ v hφ (hη v hu)) (by simp)

theorem localBlowupCompactTwoForm_chart_closed_near (b : ℝ) (hb : 0 < b)
    (φ : (ℂ × ℂ) → LocalBlowup) (v : ℂ × ℂ) (hφ : Continuous φ)
    (hv : blowupPhysicalRadiusSq (φ v) < b / 2)
    (hΩ : extDeriv (localBlowupTwoFormChart localBlowupBaseAreaForm φ) v = 0) :
    extDeriv (localBlowupTwoFormChart (localBlowupCompactTwoForm b) φ) v = 0 := by
  have he : localBlowupTwoFormChart (localBlowupCompactTwoForm b) φ =ᶠ[𝓝 v]
      (fun w => (-1 : ℝ) • localBlowupTwoFormChart localBlowupBaseAreaForm φ w) := by
    filter_upwards [(isOpen_lt (blowupPhysicalRadiusSq_smooth.continuous.comp hφ)
      continuous_const).mem_nhds hv] with w hw
    unfold localBlowupTwoFormChart
    rw [localBlowupCompactTwoForm_near_exceptional b hb _ hw]
    apply ContinuousAlternatingMap.ext
    intro t
    change -((localBlowupBaseAreaForm (φ w)).compContinuousLinearMap (localBlowupChartTangent φ w) t) =
      (-1 : ℝ) * ((localBlowupBaseAreaForm (φ w)).compContinuousLinearMap (localBlowupChartTangent φ w) t)
    ring
  rw [he.extDeriv_eq]
  change extDeriv ((-1 : ℝ) • localBlowupTwoFormChart localBlowupBaseAreaForm φ) v = 0
  rw [extDeriv_smul, hΩ]
  simp

theorem localBlowupCompactTwoForm_north_closed (b : ℝ) (hb : 0 < b) (v : ℂ × ℂ) :
    extDeriv (localBlowupTwoFormChart (localBlowupCompactTwoForm b) northBlowupFrom) v = 0 := by
  by_cases hu : v.2 = 0
  · apply localBlowupCompactTwoForm_chart_closed_near b hb northBlowupFrom v northBlowupFrom_smooth.continuous
      _ (localBlowupBaseAreaChart_north_closed v)
    rw [blowupPhysicalRadiusSq_eq, northBlowupFrom_physical_radius_sq, hu]
    simp only [map_zero, mul_zero]
    linarith
  · apply localBlowupCompactTwoForm_chart_closed_offzero b northBlowupFrom v hu northBlowupFrom_smooth
      localBlowupAngularChart_north_smoothAt
    intro w hw
    rw [localBlowupBaseAreaChart_north]
    exact localBlowupAngularOneChart_north_extDeriv w hw

theorem localBlowupCompactTwoForm_south_closed (b : ℝ) (hb : 0 < b) (v : ℂ × ℂ) :
    extDeriv (localBlowupTwoFormChart (localBlowupCompactTwoForm b) southBlowupFrom) v = 0 := by
  by_cases hu : v.2 = 0
  · apply localBlowupCompactTwoForm_chart_closed_near b hb southBlowupFrom v southBlowupFrom_smooth.continuous
      _ (localBlowupBaseAreaChart_south_closed v)
    rw [blowupPhysicalRadiusSq_eq, southBlowupFrom_physical_radius_sq, hu]
    simp only [map_zero, mul_zero]
    linarith
  · apply localBlowupCompactTwoForm_chart_closed_offzero b southBlowupFrom v hu southBlowupFrom_smooth
      localBlowupAngularChart_south_smoothAt
    intro w hw
    rw [localBlowupBaseAreaChart_south]
    exact localBlowupAngularOneChart_south_extDeriv w hw

end KnotHolonomy.Dots.Development.ImmersedCobordism
