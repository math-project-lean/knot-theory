import KnotHolonomy.ContractRevision20261109.SourceIntervalClampHomotopy

/-! Strict core-complement preservation before terminal clamp time. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
open Set
namespace KnotHolonomy.ContractRevision20261109.SourceIntervalClampStrict
open SourceIntervalClampHomotopy

theorem clampTime_lt_threshold (c : ℝ) (s : ClampTime) (t : ℝ)
    (hs : s.val<1) (ht : t<c) : clampTime c s t<c := by
  rw [clampTime,max_eq_right ht.le]
  nlinarith [mul_pos (sub_pos.mpr hs) (sub_pos.mpr ht)]

theorem clampTime_lt_threshold_iff (c : ℝ) (s : ClampTime) (t : ℝ)
    (hs : s.val<1) : clampTime c s t<c ↔ t<c :=
  ⟨fun h => lt_of_le_of_lt (clampTime_ge c s t) h,
   clampTime_lt_threshold c s t hs⟩

theorem coordinateClamp_strict_initial (A : Type*) (w c : ℝ) (hc : c≤w)
    (s : ClampTime) (hs : s.val<1) (q : A×Icc (0:ℝ) w) (hq : q.2.val<c) :
    (coordinateClamp A w c hc s q).2.val<c :=
  clampTime_lt_threshold c s q.2.val hs hq

#print axioms clampTime_lt_threshold_iff
end KnotHolonomy.ContractRevision20261109.SourceIntervalClampStrict
