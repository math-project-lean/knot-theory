import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false

namespace Knot036.Tail

open Set
open scoped ContDiff

/-- The collar time at the beginning of the homotopy. -/
def collarBase (γ t : ℝ) : ℝ :=
  t + Real.smoothTransition ((4 * t + 3 * γ) / γ) * (-γ / 4 - t)

/-- Interpolate smoothly from the initial collar time to the original time. -/
def collarTime (γ t s : ℝ) : ℝ :=
  collarBase γ t + Real.smoothTransition s * (t - collarBase γ t)

theorem collarBase_smooth (γ : ℝ) : ContDiff ℝ ∞ (collarBase γ) := by
  have harg : ContDiff ℝ ∞ (fun t : ℝ ↦ (4 * t + 3 * γ) / γ) :=
    ((contDiff_const.mul contDiff_id).add contDiff_const).div_const γ
  have hweight : ContDiff ℝ ∞ (fun t : ℝ ↦ Real.smoothTransition ((4 * t + 3 * γ) / γ)) :=
    Real.smoothTransition.contDiff.comp harg
  exact contDiff_id.add (hweight.mul (contDiff_const.sub contDiff_id))

theorem collarTime_smooth (γ : ℝ) :
    ContDiff ℝ ∞ (fun z : ℝ × ℝ ↦ collarTime γ z.1 z.2) := by
  have hbase : ContDiff ℝ ∞ (fun z : ℝ × ℝ ↦ collarBase γ z.1) :=
    (collarBase_smooth γ).comp contDiff_fst
  have hweight : ContDiff ℝ ∞ (fun z : ℝ × ℝ ↦ Real.smoothTransition z.2) :=
    Real.smoothTransition.contDiff.comp contDiff_snd
  exact hbase.add (hweight.mul (contDiff_fst.sub hbase))

theorem collarTime_zero (γ t : ℝ) : collarTime γ t 0 = collarBase γ t := by
  simp [collarTime, Real.smoothTransition.zero]

theorem collarTime_one (γ t : ℝ) : collarTime γ t 1 = t := by
  rw [collarTime, Real.smoothTransition.one, one_mul] <;> ring

theorem collarTime_left {γ t : ℝ} (hg : 0 < γ) (ht : t ≤ -3 * γ / 4) (s : ℝ) :
    collarTime γ t s = t := by
  have harg : (4 * t + 3 * γ) / γ ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) hg.le
  have hbase : collarBase γ t = t := by
    simp [collarBase, Real.smoothTransition.zero_of_nonpos harg]
  simp [collarTime, hbase]

theorem collarBase_right {γ t : ℝ} (hg : 0 < γ) (ht : -γ / 2 ≤ t) :
    collarBase γ t = -γ / 4 := by
  have harg : 1 ≤ (4 * t + 3 * γ) / γ := (le_div_iff₀ hg).2 (by linarith)
  rw [collarBase, Real.smoothTransition.one_of_one_le harg, one_mul] <;> ring

private theorem collarBlend_mem {S : Set ℝ} (hS : Convex ℝ S) {a b s : ℝ}
    (ha : a ∈ S) (hb : b ∈ S) : a + Real.smoothTransition s * (b - a) ∈ S := by
  let w := Real.smoothTransition s
  change a + w * (b - a) ∈ S
  rw [show a + w * (b - a) = (1 - w) * a + w * b by ring]
  exact hS ha hb (sub_nonneg.mpr (Real.smoothTransition.le_one s))
    (Real.smoothTransition.nonneg s) (sub_add_cancel 1 w)

theorem collarBase_neg {γ : ℝ} (hg : 0 < γ) (t : ℝ) : collarBase γ t < 0 := by
  have htop : -γ / 4 < 0 := by linarith
  by_cases ht : -γ / 2 ≤ t
  · simpa only [collarBase_right hg ht] using htop
  · have htn : t < 0 := by
      have hlt := lt_of_not_ge ht
      linarith
    change t + Real.smoothTransition ((4 * t + 3 * γ) / γ) * (-γ / 4 - t) ∈ Iio (0 : ℝ)
    exact collarBlend_mem (convex_Iio (0 : ℝ)) htn htop

theorem collarTime_gt {γ t : ℝ} (hg : 0 < γ) (ht : -γ < t) (s : ℝ) :
    -γ < collarTime γ t s := by
  have hmid : -γ < -γ / 4 := by linarith
  have hbase : collarBase γ t ∈ Ioi (-γ) :=
    collarBlend_mem (convex_Ioi (-γ)) ht hmid
  exact collarBlend_mem (convex_Ioi (-γ)) hbase ht

#print axioms collarBase
#print axioms collarTime
#print axioms collarBase_smooth
#print axioms collarTime_smooth
#print axioms collarTime_zero
#print axioms collarTime_one
#print axioms collarTime_left
#print axioms collarBase_right
#print axioms collarBase_neg
#print axioms collarTime_gt

end Knot036.Tail
