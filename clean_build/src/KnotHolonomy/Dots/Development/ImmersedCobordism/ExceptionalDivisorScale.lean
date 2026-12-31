import KnotHolonomy.Dots.Development.ImmersedCobordism.BlowupCutoffSign
import KnotHolonomy.Dots.Development.ImmersedCobordism.BlowupPhysicalUnitSection

/-! # A genuine smooth positive cutoff of the tautological vector's length -/
noncomputable section
open Set Function Filter Manifold
open scoped Topology ContDiff Manifold
set_option maxHeartbeats 1200000
namespace KnotHolonomy.Dots.Development.ImmersedCobordism

def exceptionalDivisorScale (b t : ℝ) : ℝ :=
  -blowupRadialCutoff b t + (blowupRadialCutoff b t + 1) * (Real.sqrt t)⁻¹

theorem exceptionalDivisorScale_near_zero (b t : ℝ) (hb : 0 < b) (ht : t ≤ b / 2) :
    exceptionalDivisorScale b t = 1 := by
  rw [exceptionalDivisorScale, blowupRadialCutoff_near_zero b t hb ht]
  ring

theorem exceptionalDivisorScale_outside (b t : ℝ) (hb : 0 < b) (ht : b ≤ t) :
    exceptionalDivisorScale b t = (Real.sqrt t)⁻¹ := by
  rw [exceptionalDivisorScale, blowupRadialCutoff_outside b t hb ht]
  ring

theorem exceptionalDivisorScale_smooth (b : ℝ) (hb : 0 < b) : ContDiff ℝ ∞ (exceptionalDivisorScale b) := by
  apply contDiff_iff_contDiffAt.mpr
  intro t
  by_cases ht : t < b / 2
  · apply (contDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq
    filter_upwards [isOpen_Iio.mem_nhds ht] with u hu
    exact exceptionalDivisorScale_near_zero b u hb hu.le
  · have hp : 0 < t := by linarith [not_lt.mp ht]
    have hi : ContDiffAt ℝ ∞ (fun u : ℝ => (Real.sqrt u)⁻¹) t :=
      (Real.contDiffAt_sqrt hp.ne').inv (Real.sqrt_pos.mpr hp).ne'
    exact (blowupRadialCutoff_smooth b).contDiffAt.neg.add
      (((blowupRadialCutoff_smooth b).contDiffAt.add contDiffAt_const).mul hi)

theorem exceptionalDivisorScale_pos (b t : ℝ) (hb : 0 < b) (ht : 0 ≤ t) :
    0 < exceptionalDivisorScale b t := by
  by_cases hz : t = 0
  · rw [hz, exceptionalDivisorScale_near_zero b 0 hb (by linarith)]
    norm_num
  · have hp : 0 < t := lt_of_le_of_ne ht (Ne.symm hz)
    have hi : 0 < (Real.sqrt t)⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr hp)
    have hbounds := blowupRadialCutoff_bounds b t
    by_cases hc : blowupRadialCutoff b t = -1
    · rw [exceptionalDivisorScale, hc]
      norm_num
    · have ha : 0 < blowupRadialCutoff b t + 1 := by
        have hn : -1 < blowupRadialCutoff b t := lt_of_le_of_ne hbounds.1 (Ne.symm hc)
        linarith
      exact add_pos_of_nonneg_of_pos (neg_nonneg.mpr hbounds.2) (mul_pos ha hi)

end KnotHolonomy.Dots.Development.ImmersedCobordism
