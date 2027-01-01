import Mathlib.Algebra.Order.Star.Real
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false

namespace Knot036.Tail

open Set MeasureTheory

theorem truncated_swing (r T : ℝ) (hr : 1 ≤ r) (hT : r ≤ T) (F : ℝ → ℝ) :
    (∫ s in Icc (0 : ℝ) T, if 1 + s ≤ r then F s else 0) =
      ∫ s in Icc (0 : ℝ) (r - 1), F s := by
  let S := Iic (r - 1)
  have hMeas : MeasurableSet S := measurableSet_Iic
  have hIndicator : (fun s : ℝ => if 1 + s ≤ r then F s else 0) = S.indicator F := by
    funext s
    by_cases hs : 1 + s ≤ r
    · have hS : s ∈ S := by
        change s ≤ r - 1
        linarith only [hs]
      simp only [if_pos hs, indicator_of_mem hS]
    · have hS : s ∉ S := by
        change ¬s ≤ r - 1
        intro hsr
        exact hs (by linarith only [hsr])
      simp only [if_neg hs, indicator_of_notMem hS]
  have hEnd : r - 1 ≤ T := by linarith only [hT]
  have hInter : S ∩ Icc (0 : ℝ) T = Icc (0 : ℝ) (r - 1) := by
    ext s
    constructor
    · intro hs
      exact ⟨hs.2.1, hs.1⟩
    · intro hs
      exact ⟨hs.2, hs.1, hs.2.trans hEnd⟩
  rw [hIndicator, integral_indicator hMeas, Measure.restrict_restrict hMeas, hInter]

theorem truncated_nonneg (r T : ℝ) (F : ℝ → ℝ) (h : ∀ s, 0 ≤ F s) :
    0 ≤ ∫ s in Icc (0 : ℝ) T, if 1 + s ≤ r then F s else 0 := by
  refine integral_nonneg (fun s => ?_)
  change (0:ℝ) ≤ if 1 + s ≤ r then F s else 0
  by_cases hs : 1 + s ≤ r
  · simpa only [if_pos hs] using h s
  · simp only [if_neg hs, le_rfl]

#print axioms truncated_swing
#print axioms truncated_nonneg

end Knot036.Tail
end
