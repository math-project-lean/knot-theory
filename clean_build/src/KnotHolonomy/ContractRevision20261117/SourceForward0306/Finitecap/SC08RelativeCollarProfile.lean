import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC07CollarPushTopology
noncomputable section
set_option autoImplicit false
open Set
open scoped ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC08
open SC07

/-- The inward push of SC07 cannot preserve the relative subcomplex. The
same collar cutoff instead contracts the inner slab to the boundary. -/
def collapseNormal (ε : ℝ) (st : ℝ × ℝ) : ℝ :=
  (1 - Real.smoothTransition st.1 * (1 - collarWeight ε st.2)) * st.2

theorem collapseNormal_mem {ε s t : ℝ} (ht : t ∈ Ico 0 ε) :
    collapseNormal ε (s,t) ∈ Ico 0 ε := by
  have h : Real.smoothTransition s * (1 - collarWeight ε t) ∈ Icc (0:ℝ) 1 := by
    constructor
    · exact mul_nonneg (Real.smoothTransition.nonneg _) (sub_nonneg.mpr (collarWeight_mem ε t).2)
    · calc
        _ ≤ 1 * (1 - collarWeight ε t) := mul_le_mul_of_nonneg_right
          (Real.smoothTransition.le_one _) (sub_nonneg.mpr (collarWeight_mem ε t).2)
        _ ≤ 1 := by simpa using (collarWeight_mem ε t).1
  exact ⟨mul_nonneg (sub_nonneg.mpr h.2) ht.1,
    (mul_le_of_le_one_left ht.1 (sub_le_self _ h.1)).trans_lt ht.2⟩

theorem collapseNormal_zero (ε s : ℝ) : collapseNormal ε (s,0) = 0 := by
  simp [collapseNormal]

theorem collapseNormal_start {ε s t : ℝ} (hs : s ≤ 0) :
    collapseNormal ε (s,t) = t := by
  simp [collapseNormal,Real.smoothTransition.zero_of_nonpos hs]

theorem collapseNormal_stop {ε s t : ℝ} (hs : 1 ≤ s) :
    collapseNormal ε (s,t) = collarWeight ε t * t := by
  simp only [collapseNormal,Real.smoothTransition.one_of_one_le hs,one_mul,sub_sub_cancel]

theorem collapseNormal_inner {ε t : ℝ} (hε : 0 < ε) (ht : t ≤ ε/8) :
    collapseNormal ε (1,t) = 0 := by
  rw [collapseNormal_stop le_rfl]
  have h : collarWeight ε t = 0 := Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht) (by linarith))
  rw [h,zero_mul]

theorem collapseNormal_fixed {ε s t : ℝ} (hε : 0 < ε) (ht : ε/2 ≤ t) :
    collapseNormal ε (s,t) = t := by
  have h : collarWeight ε t = 1 := Real.smoothTransition.one_of_one_le
    ((le_div_iff₀ (show 0 < 3 * ε / 8 by linarith)).mpr (by linarith))
  simp [collapseNormal,h]

theorem collapseNormal_smooth (ε : ℝ) : ContDiff ℝ ∞ (collapseNormal ε) := by
  have hs := Real.smoothTransition.contDiff.comp
    (contDiff_fst : ContDiff ℝ ∞ (Prod.fst : ℝ × ℝ → ℝ))
  have hw : ContDiff ℝ ∞ (collarWeight ε) :=
    Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)
  exact (contDiff_const.sub (hs.mul (contDiff_const.sub (hw.comp contDiff_snd)))).mul contDiff_snd

/-- Uniform bound used for compactness of the moving primitive: the collar
track of a point at normal depth t never moves farther inside than t. -/
theorem collapseNormal_le {ε s t : ℝ} (ht : 0 ≤ t) :
    collapseNormal ε (s,t) ≤ t :=
  mul_le_of_le_one_left ht (sub_le_self _
    (mul_nonneg (Real.smoothTransition.nonneg _) (sub_nonneg.mpr (collarWeight_mem ε t).2)))

#print axioms collapseNormal_mem
#print axioms collapseNormal_zero
#print axioms collapseNormal_start
#print axioms collapseNormal_stop
#print axioms collapseNormal_inner
#print axioms collapseNormal_fixed
#print axioms collapseNormal_smooth
#print axioms collapseNormal_le
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC08
