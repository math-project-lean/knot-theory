import Pro002V004.OriginalFixedEndStripCutoff
import Pro002Resume.OriginalEndSmoothMap

noncomputable section
open Set Function MeasureTheory
open KnotHolonomy.FullContracts20261013
open scoped Topology ContDiff ENNReal
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 400000

namespace Pro002V004.OriginalFixedEndStripTimeSet

/-- The fixed nonzero strip cutoff has one compact support in the actual
positive-time parameter. This compact set is selected before the boundary
core vector and lies wholly in the same inner strip `1 < t < 2`. -/
theorem the_fixed_reference_strip_cutoff_has_one_actual_compact_time_set :
    ∃ (eta : ℝ → ℝ) (J : Set ↥Completion.PositiveTime),
      ContDiff ℝ ∞ eta ∧ HasCompactSupport eta ∧
      tsupport eta ⊆ Ioo (1 : ℝ) 2 ∧ eta (3/2) = 1 ∧
      (∀ t, 0 ≤ eta t ∧ eta t ≤ 1) ∧ IsCompact J ∧
      (∀ t : ↥Completion.PositiveTime, t ∉ J → eta t.val = 0) ∧
      (∀ t ∈ J, 1 < t.val ∧ t.val < 2) ∧
      ∃ h0 : MemLp eta 2 (volume : Measure ℝ),
        MemLp (deriv eta) 2 (volume : Measure ℝ) ∧ 0 < ‖h0.toLp eta‖ := by
  obtain ⟨eta,hSmooth,hCompact,hSupport,hCenter,hUnit,h0,h1,hNorm⟩ :=
    OriginalFixedEndStripCutoff.one_fixed_reference_strip_has_its_nonzero_smooth_L2_cutoff
  let J : Set ↥Completion.PositiveTime := Subtype.val ⁻¹' tsupport eta
  have hRange : tsupport eta ⊆ Set.range (Subtype.val : ↥Completion.PositiveTime → ℝ) := by
    intro t ht
    exact ⟨⟨t,lt_trans (by norm_num : (0 : ℝ) < 1) (hSupport ht).1⟩,rfl⟩
  have hJ : IsCompact J :=
    Topology.IsEmbedding.subtypeVal.isInducing.isCompact_preimage' hCompact hRange
  refine ⟨eta,J,hSmooth,hCompact,hSupport,hCenter,hUnit,hJ,?_,?_,h0,h1,hNorm⟩
  · intro t ht
    exact image_eq_zero_of_notMem_tsupport ht
  · intro t ht
    exact hSupport ht

end Pro002V004.OriginalFixedEndStripTimeSet
