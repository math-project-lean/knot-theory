import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.OpenPos

noncomputable section
open Set Function Filter MeasureTheory
open scoped Topology ContDiff ENNReal
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 400000

namespace Pro002V004.OriginalFixedEndStripCutoff

/-- One fixed nonzero smooth time cutoff in the reference strip 1<t<2.
It is chosen before any boundary compact-core vector, and both its value
and derivative have the actual Lebesgue L2 norm needed in the strip estimate. -/
theorem one_fixed_reference_strip_has_its_nonzero_smooth_L2_cutoff :
    ∃ eta : ℝ → ℝ,
      ContDiff ℝ ∞ eta ∧ HasCompactSupport eta ∧
      tsupport eta ⊆ Ioo (1 : ℝ) 2 ∧
      eta (3/2) = 1 ∧ (∀ t, 0 ≤ eta t ∧ eta t ≤ 1) ∧
      ∃ h0 : MemLp eta 2 (volume : Measure ℝ),
        MemLp (deriv eta) 2 (volume : Measure ℝ) ∧ 0 < ‖h0.toLp eta‖ := by
  classical
  let b : ContDiffBump (3/2 : ℝ) :=
    { rIn := 1/8
      rOut := 1/4
      rIn_pos := by norm_num
      rIn_lt_rOut := by norm_num }
  have hSmooth : ContDiff ℝ ∞ (fun t => b t) := b.contDiff
  have hCompact : HasCompactSupport (fun t => b t) := b.hasCompactSupport
  have hSupport : tsupport (fun t => b t) ⊆ Ioo (1 : ℝ) 2 := by
    intro t ht
    rw [b.tsupport_eq] at ht
    have hAbs : |t - 3/2| ≤ (1/4 : ℝ) := by
      simpa only [Metric.mem_closedBall,Real.dist_eq,b] using ht
    obtain ⟨hl,hr⟩ := abs_le.mp hAbs
    constructor <;> linarith
  have hCenter : b (3/2 : ℝ) = 1 := by
    apply b.one_of_mem_closedBall
    change dist (3/2 : ℝ) (3/2) ≤ (1/8 : ℝ)
    norm_num
  have h0 : MemLp (fun t => b t) 2 (volume : Measure ℝ) :=
    b.continuous.memLp_of_hasCompactSupport hCompact
  have h1 : MemLp (deriv fun t => b t) 2 (volume : Measure ℝ) :=
    (hSmooth.continuous_deriv (by simp)).memLp_of_hasCompactSupport hCompact.deriv
  have hNonzero : h0.toLp (fun t => b t) ≠ 0 := by
    intro hz
    have hAE : (fun t => b t) =ᵐ[(volume : Measure ℝ)] (fun _ => (0 : ℝ)) :=
      h0.coeFn_toLp.symm.trans (by rw [hz]; exact Lp.coeFn_zero ℝ 2 volume)
    have hAll : (fun t => b t) = (fun _ => (0 : ℝ)) :=
      Measure.eq_of_ae_eq hAE b.continuous continuous_const
    have h := congrFun hAll (3/2 : ℝ)
    rw [hCenter] at h
    norm_num at h
  exact ⟨fun t => b t,hSmooth,hCompact,hSupport,hCenter,
    fun _ => ⟨b.nonneg,b.le_one⟩,h0,h1,norm_pos_iff.mpr hNonzero⟩

end Pro002V004.OriginalFixedEndStripCutoff
