import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC01
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
noncomputable section
set_option autoImplicit false
open Set
open scoped ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC07

def collarWeight (ε t : ℝ) : ℝ := Real.smoothTransition ((t - ε / 8) / (3 * ε / 8))

def endpointNormal (ε t : ℝ) : ℝ :=
  collarWeight ε t * t + (1 - collarWeight ε t) * (ε / 4)

def normalHomotopy (ε : ℝ) (st : ℝ × ℝ) : ℝ :=
  (1 - Real.smoothTransition st.1) * st.2 +
    Real.smoothTransition st.1 * endpointNormal ε st.2

theorem collarWeight_mem (ε t : ℝ) : collarWeight ε t ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

theorem endpointNormal_constant {ε t : ℝ} (hε : 0 < ε) (ht : t ≤ ε / 8) :
    endpointNormal ε t = ε / 4 := by
  have h : collarWeight ε t = 0 := Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht) (by linarith))
  simp [endpointNormal,h]

theorem endpointNormal_identity {ε t : ℝ} (hε : 0 < ε) (ht : ε / 2 ≤ t) :
    endpointNormal ε t = t := by
  have h : collarWeight ε t = 1 := Real.smoothTransition.one_of_one_le
    ((le_div_iff₀ (show 0 < 3 * ε / 8 by linarith)).mpr (by linarith))
  simp [endpointNormal,h]

theorem endpointNormal_pos_lt {ε t : ℝ} (hε : 0 < ε) (ht : t ∈ Ico 0 ε) :
    endpointNormal ε t ∈ Ioo 0 ε := by
  obtain ⟨h₀,h₁⟩ := collarWeight_mem ε t
  have hc : 0 < ε / 4 := by linarith
  constructor
  · by_cases h : t ≤ ε / 8
    · rw [endpointNormal_constant hε h]; exact hc
    · have hp : 0 < t := lt_of_lt_of_le (by linarith : 0 < ε / 8) (le_of_lt (not_le.mp h))
      unfold endpointNormal
      by_cases hw : 0 < collarWeight ε t
      · exact add_pos_of_pos_of_nonneg (mul_pos hw hp) (mul_nonneg (sub_nonneg.mpr h₁) hc.le)
      · have hz : collarWeight ε t = 0 := le_antisymm (not_lt.mp hw) h₀
        simp [hz,hc]
  · have hc' : ε / 4 < ε := by linarith
    unfold endpointNormal
    calc
      _ < collarWeight ε t * ε + (1 - collarWeight ε t) * ε := by
        by_cases hw : 0 < collarWeight ε t
        · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left ht.2 hw)
            (mul_le_mul_of_nonneg_left hc'.le (sub_nonneg.mpr h₁))
        · have hz : collarWeight ε t = 0 := le_antisymm (not_lt.mp hw) h₀
          simpa [hz] using hc'
      _ = ε := by ring

theorem normalHomotopy_time_start {ε s t : ℝ} (hs : s ≤ 0) :
    normalHomotopy ε (s,t) = t := by
  simp [normalHomotopy, Real.smoothTransition.zero_of_nonpos hs]

theorem normalHomotopy_time_stop {ε s t : ℝ} (hs : 1 ≤ s) :
    normalHomotopy ε (s,t) = endpointNormal ε t := by
  simp [normalHomotopy, Real.smoothTransition.one_of_one_le hs]

theorem normalHomotopy_fixed {ε s t : ℝ} (hε : 0 < ε) (ht : ε / 2 ≤ t) :
    normalHomotopy ε (s,t) = t := by
  unfold normalHomotopy
  rw [endpointNormal_identity hε ht]
  ring

theorem normalHomotopy_mem {ε s t : ℝ} (hε : 0 < ε) (ht : t ∈ Ico 0 ε) :
    normalHomotopy ε (s,t) ∈ Ico 0 ε := by
  have hz := endpointNormal_pos_lt hε ht
  have h₀ := Real.smoothTransition.nonneg s
  have h₁ := sub_nonneg.mpr (Real.smoothTransition.le_one s)
  constructor
  · exact add_nonneg (mul_nonneg h₁ ht.1) (mul_nonneg h₀ hz.1.le)
  · unfold normalHomotopy
    calc
      _ < (1 - Real.smoothTransition s) * ε + Real.smoothTransition s * ε := by
        by_cases hw : 0 < Real.smoothTransition s
        · exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left ht.2.le h₁)
            (mul_lt_mul_of_pos_left hz.2 hw)
        · have hzero : Real.smoothTransition s = 0 := le_antisymm (not_lt.mp hw) h₀
          simpa [hzero] using ht.2
      _ = ε := by ring

theorem normalHomotopy_positive {ε s t : ℝ} (hε : 0 < ε) (ht : t ∈ Ioo 0 ε) :
    0 < normalHomotopy ε (s,t) := by
  have hn := (endpointNormal_pos_lt hε ⟨ht.1.le,ht.2⟩).1
  have h₀ := Real.smoothTransition.nonneg s
  have h₁ := sub_nonneg.mpr (Real.smoothTransition.le_one s)
  unfold normalHomotopy
  by_cases hw : 0 < Real.smoothTransition s
  · exact add_pos_of_nonneg_of_pos (mul_nonneg h₁ ht.1.le) (mul_pos hw hn)
  · have hzero : Real.smoothTransition s = 0 := le_antisymm (not_lt.mp hw) h₀
    simpa [hzero] using ht.1

theorem endpointNormal_smooth (ε : ℝ) : ContDiff ℝ ∞ (endpointNormal ε) := by
  have hc : ContDiff ℝ ∞ (collarWeight ε) :=
    Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)
  exact (hc.mul contDiff_id).add ((contDiff_const.sub hc).mul contDiff_const)

theorem normalHomotopy_smooth (ε : ℝ) : ContDiff ℝ ∞ (normalHomotopy ε) := by
  have hs := Real.smoothTransition.contDiff.comp
    (contDiff_fst : ContDiff ℝ ∞ (Prod.fst : ℝ × ℝ → ℝ))
  exact ((contDiff_const.sub hs).mul contDiff_snd).add
    (hs.mul ((endpointNormal_smooth ε).comp contDiff_snd))

#print axioms normalHomotopy_smooth
#print axioms normalHomotopy_mem
#print axioms endpointNormal_constant
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC07
