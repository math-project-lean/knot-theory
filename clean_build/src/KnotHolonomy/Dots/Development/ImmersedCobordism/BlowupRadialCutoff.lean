import KnotHolonomy.Dots.Development.ImmersedCobordism.BlowupPhysicalAngularForm
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! # Actual smooth cutoffs in the physical squared radius -/
noncomputable section
open Set Function Filter Manifold
open scoped Topology ContDiff Manifold
set_option maxHeartbeats 900000
namespace KnotHolonomy.Dots.Development.ImmersedCobordism

def blowupRadialCutoff (b t : ℝ) : ℝ := Real.smoothTransition (2 * t / b - 1) - 1

theorem blowupRadialCutoff_smooth (b : ℝ) : ContDiff ℝ ∞ (blowupRadialCutoff b) :=
  (Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).div_const b |>.sub contDiff_const)).sub contDiff_const

theorem blowupRadialCutoff_near_zero (b t : ℝ) (hb : 0 < b) (ht : t ≤ b / 2) :
    blowupRadialCutoff b t = -1 := by
  unfold blowupRadialCutoff
  rw [Real.smoothTransition.zero_of_nonpos]
  · norm_num
  · apply sub_nonpos.mpr
    apply (div_le_iff₀ hb).mpr
    linarith

theorem blowupRadialCutoff_outside (b t : ℝ) (hb : 0 < b) (ht : b ≤ t) :
    blowupRadialCutoff b t = 0 := by
  unfold blowupRadialCutoff
  rw [Real.smoothTransition.one_of_one_le]
  · norm_num
  · have h : (2 : ℝ) ≤ 2 * t / b := (le_div_iff₀ hb).mpr (by linarith)
    linarith

theorem blowupRadialCutoff_deriv_near_zero (b t : ℝ) (hb : 0 < b) (ht : t < b / 2) :
    deriv (blowupRadialCutoff b) t = 0 := by
  have he : blowupRadialCutoff b =ᶠ[𝓝 t] (fun _ : ℝ => -1) := by
    filter_upwards [isOpen_Iio.mem_nhds ht] with u hu
    exact blowupRadialCutoff_near_zero b u hb hu.le
  rw [he.deriv_eq]
  simp

theorem blowupRadialCutoff_deriv_outside (b t : ℝ) (hb : 0 < b) (ht : b < t) :
    deriv (blowupRadialCutoff b) t = 0 := by
  have he : blowupRadialCutoff b =ᶠ[𝓝 t] (fun _ : ℝ => 0) := by
    filter_upwards [isOpen_Ioi.mem_nhds ht] with u hu
    exact blowupRadialCutoff_outside b u hb hu.le
  rw [he.deriv_eq]
  simp

theorem blowupPhysicalRadiusSq_smooth :
    ContMDiff 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℝ) ∞ blowupPhysicalRadiusSq := by
  exact (complex_normSq_smooth.contMDiff.comp
    ((ContinuousLinearMap.fst ℝ ℂ ℂ).contDiff.contMDiff.comp localBlowdown_smooth)).add
      (complex_normSq_smooth.contMDiff.comp
        ((ContinuousLinearMap.snd ℝ ℂ ℂ).contDiff.contMDiff.comp localBlowdown_smooth))

def localBlowupCutoff (b : ℝ) (x : LocalBlowup) : ℝ := blowupRadialCutoff b (blowupPhysicalRadiusSq x)

theorem localBlowupCutoff_smooth (b : ℝ) :
    ContMDiff 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℝ) ∞ (localBlowupCutoff b) :=
  (blowupRadialCutoff_smooth b).contMDiff.comp blowupPhysicalRadiusSq_smooth

def localBlowupCutoffDifferential (b : ℝ) (x : LocalBlowup) : TangentSpace 𝓘(ℝ, ℂ × ℂ) x →L[ℝ] ℝ :=
  mvfderiv 𝓘(ℝ, ℂ × ℂ) (localBlowupCutoff b) x

theorem localBlowupCutoffDifferential_near_zero (b : ℝ) (hb : 0 < b) (x : LocalBlowup)
    (hx : blowupPhysicalRadiusSq x < b / 2) : localBlowupCutoffDifferential b x = 0 := by
  have he : localBlowupCutoff b =ᶠ[𝓝 x] (fun _ : LocalBlowup => -1) := by
    filter_upwards [(isOpen_lt blowupPhysicalRadiusSq_smooth.continuous continuous_const).mem_nhds hx] with y hy
    exact blowupRadialCutoff_near_zero b _ hb hy.le
  unfold localBlowupCutoffDifferential mvfderiv
  rw [he.mfderiv_eq]
  simp

theorem localBlowupCutoffDifferential_outside (b : ℝ) (hb : 0 < b) (x : LocalBlowup)
    (hx : b < blowupPhysicalRadiusSq x) : localBlowupCutoffDifferential b x = 0 := by
  have he : localBlowupCutoff b =ᶠ[𝓝 x] (fun _ : LocalBlowup => 0) := by
    filter_upwards [(isOpen_lt continuous_const blowupPhysicalRadiusSq_smooth.continuous).mem_nhds hx] with y hy
    exact blowupRadialCutoff_outside b _ hb hy.le
  unfold localBlowupCutoffDifferential mvfderiv
  rw [he.mfderiv_eq]
  simp

end KnotHolonomy.Dots.Development.ImmersedCobordism
