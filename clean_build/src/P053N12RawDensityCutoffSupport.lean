import P053N12RawDensityCutoffFormula
import KnotHolonomy.ContractRevision20261020.PositiveWeightNativeCompactMiddle
import KnotHolonomy.ContractRevision20261020.NativeTimeSlabCover

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter
open scoped Topology

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P036OriginalTargetDensity
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ContractRevision20261020.PositiveWeightSupply
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ContractRevision20261020.NativeTimeSlabCover
universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega)

/-- The actual smooth end profile is bounded by literal attached time. -/
theorem originalTimeProfile_le_time (p : Completion.Ambient d) :
    originalTimeProfile S p ≤ actualAttachedTime d p := by
  by_cases ht : 0 < actualAttachedTime d p
  · obtain ⟨side,q,rfl⟩ := exists_actualOpenEnd_of_attachedTime_pos d p ht
    rw [originalTimeProfile, actualEndProfile_openEnd_all,
      actualAttachedTime_openEnd_all]
    simp only [ite_true, one_mul]
    unfold endCutoffTime
    exact mul_le_of_le_one_right (le_of_lt q.2.property)
      (Real.smoothTransition.le_one _)
  · rw [originalTimeProfile, actualEndProfile_eq_zero_of_time_le d _ _ p (by linarith)]
    exact nativeActualAttachedTime_nonneg d p

/-- No new time coordinate is chosen: outside the original compact
middle the fixed smooth profile is literal attached time. -/
theorem originalTimeProfile_eq_time (p : Completion.Ambient d)
    (ht : 1 < actualAttachedTime d p) :
    originalTimeProfile S p = actualAttachedTime d p := by
  rcases nativeCompletion_middle_or_exact_tail d p with hm | ⟨side,q,hq,rfl⟩
  · linarith
  · rw [originalTimeProfile, actualEndProfile_openEnd d _ _ side q hq,
      actualAttachedTime_openEnd_all]
    simp

theorem originalTimeCutoff_one_of_time_le (R : ℝ) (p : Completion.Ambient d)
    (ht : actualAttachedTime d p ≤ R) : originalTimeCutoff S R p = 1 := by
  have h := originalTimeProfile_le_time S p
  unfold originalTimeCutoff
  rw [Real.smoothTransition.zero_of_nonpos (by linarith)]
  ring

theorem originalTimeCutoff_zero_of_time_ge (R : ℝ) (hR : 2 ≤ R)
    (p : Completion.Ambient d) (ht : R+1 ≤ actualAttachedTime d p) :
    originalTimeCutoff S R p = 0 := by
  unfold originalTimeCutoff
  rw [originalTimeProfile_eq_time S p (by linarith),
    Real.smoothTransition.one_of_one_le (by linarith)]
  ring

theorem originalTimeCutoff_tsupport_subset (R : ℝ) (hR : 2 ≤ R) :
    tsupport (originalTimeCutoff S R) ⊆ {p | actualAttachedTime d p ≤ R+1} := by
  apply closure_minimal
  · intro p hp
    by_contra hn
    exact hp (originalTimeCutoff_zero_of_time_ge S R hR p (by simp only [mem_setOf_eq] at hn ⊢; linarith))
  · exact isClosed_le (actualAttachedTime_continuous d) continuous_const

/-- Compact support is the original actual attached-time sublevel;
the compactness theorem is part of the fixed geometry. -/
theorem originalTimeCutoff_compact (R : ℝ) (hR : 2 ≤ R) :
    HasCompactSupport (originalTimeCutoff S R) := by
  exact (nativeAttachedTime_sublevel_isCompact d (R+1)).of_isClosed_subset
    (isClosed_tsupport _) (originalTimeCutoff_tsupport_subset S R hR)

#print axioms originalTimeProfile_le_time
#print axioms originalTimeProfile_eq_time
#print axioms originalTimeCutoff_one_of_time_le
#print axioms originalTimeCutoff_zero_of_time_ge
#print axioms originalTimeCutoff_compact
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P036OriginalTargetDensity
