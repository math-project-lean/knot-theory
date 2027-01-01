import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 1000000

namespace Knot036.Tail

open Set MeasureTheory
open scoped ContDiff

/-- Integrating from the cutoff point gives a smooth primitive with
the same zero tail. -/
theorem retro_integral (w : ℝ → ℝ) (hw : ContDiff ℝ ∞ w) (q : ℝ)
    (hz : ∀ t, q ≤ t → w t = 0) :
    ∃ η : ℝ → ℝ, ContDiff ℝ ∞ η ∧ (∀ t, HasDerivAt η (w t) t) ∧
      ∀ t, q ≤ t → η t = 0 := by
  let η (t : ℝ) := ∫ u in q..t, w u
  have hc : Continuous w := hw.continuous
  have hd (t : ℝ) : HasDerivAt η (w t) t :=
    intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable q t)
      hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  have hderiv : deriv η = w := funext fun t => (hd t).deriv
  have hη : ContDiff ℝ ∞ η := contDiff_infty_iff_deriv.mpr
    ⟨fun t => (hd t).differentiableAt, by rw [hderiv]; exact hw⟩
  refine ⟨η, hη, hd, ?_⟩
  intro t ht
  change (∫ u in q..t, w u) = 0
  calc
    _ = ∫ u in q..t, (0 : ℝ) := by
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le ht]
      intro x hx
      exact hz x hx.1
    _ = 0 := by simp

#print axioms retro_integral

end Knot036.Tail
