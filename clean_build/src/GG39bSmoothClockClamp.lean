import GG39bTranslatedSquarePartition

/-! A smooth clock retraction that is literally the original clock above a
fixed threshold, with its entire low-time image still below that threshold. -/
noncomputable section
set_option autoImplicit false
open Set Function
open scoped ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GG39bClockClamp

def clock (s δ t : ℝ) : ℝ := s+(t-s)*Real.smoothTransition ((t-s)/δ)

theorem smooth (s δ : ℝ) : ContDiff ℝ ∞ (clock s δ) :=
  contDiff_const.add ((contDiff_id.sub contDiff_const).mul
    (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const δ)))

theorem low (s δ t : ℝ) (hδ : 0<δ) (ht : t≤s) : clock s δ t=s := by
  have hh : (t-s)/δ≤0 := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht) hδ.le
  simp only [clock,Real.smoothTransition.zero_of_nonpos hh,mul_zero,add_zero]

theorem high (s δ t : ℝ) (hδ : 0<δ) (ht : s+δ≤t) : clock s δ t=t := by
  have hh : 1≤(t-s)/δ := (le_div_iff₀ hδ).mpr (by linarith)
  simp only [clock,Real.smoothTransition.one_of_one_le hh,mul_one]
  ring

theorem lower (s δ t : ℝ) (hδ : 0<δ) : s≤clock s δ t := by
  by_cases ht : t≤s
  · rw [low s δ t hδ ht]
  · have hn : 0≤t-s := sub_nonneg.mpr (le_of_not_ge ht)
    dsimp [clock]
    exact le_add_of_nonneg_right (mul_nonneg hn (Real.smoothTransition.nonneg _))

theorem below_threshold (s δ t : ℝ) (hδ : 0<δ) (ht : t≤s+δ) : clock s δ t≤s+δ := by
  by_cases hl : t≤s
  · rw [low s δ t hδ hl]
    linarith
  · have hn : 0≤t-s := sub_nonneg.mpr (le_of_not_ge hl)
    have hh := mul_le_mul_of_nonneg_left (Real.smoothTransition.le_one ((t-s)/δ)) hn
    dsimp [clock]
    linarith

#print axioms high
#print axioms below_threshold
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GG39bClockClamp
