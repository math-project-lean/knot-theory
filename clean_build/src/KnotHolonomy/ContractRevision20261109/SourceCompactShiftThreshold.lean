import KnotHolonomy.ContractRevision20261109.SourceCompactCollarShift

/-! Exact signed threshold of the same explicit collar shift. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
open Set Function Topology
namespace KnotHolonomy.ContractRevision20261109.SourceCompactShiftThreshold
open SourceCompactMobiusTime SourceCompactCollarShift

theorem timeShift_nonneg_iff {r a : ℝ} (hr : 0<r) (ha0 : -1<a) (ha1 : a<1)
    (t : ℝ) : 0≤timeShift r a t ↔ r*a≤t := by
  have hl : -r<r*a := by nlinarith [mul_pos hr (show 0<a+1 by linarith)]
  have hu : r*a<r := by nlinarith [mul_pos hr (show 0<1-a by linarith)]
  by_cases hlow : t≤-r
  · rw [timeShift_lower hr ha0 ha1 hlow]
    constructor <;> intro h <;> linarith
  by_cases hupp : r≤t
  · rw [timeShift_upper hr ha0 ha1 hupp]
    constructor <;> intro h <;> linarith
  have ht : t∈Icc (-r) r := ⟨(not_le.mp hlow).le,(not_le.mp hupp).le⟩
  have htr : t/r∈Icc (-1) 1 :=
    ⟨(le_div_iff₀ hr).2 (by linarith [ht.1]),(div_le_iff₀ hr).2 (by linarith [ht.2])⟩
  rw [timeShift_on_interval hr a ht]
  have hd := unitMobius_den_pos ha0 ha1 htr
  have he : (0:ℝ)≤unitMobius a (t/r) ↔ a≤t/r := by
    rw [unitMobius,le_div_iff₀ hd]
    simp only [zero_mul,sub_nonneg]
  rw [mul_nonneg_iff_of_pos_left hr,he,le_div_iff₀ hr]
  constructor <;> intro h <;> nlinarith

theorem timeShift_pos_iff {r a : ℝ} (hr : 0<r) (ha0 : -1<a) (ha1 : a<1)
    (t : ℝ) : 0<timeShift r a t ↔ r*a<t := by
  have hl : -r<r*a := by nlinarith [mul_pos hr (show 0<a+1 by linarith)]
  have hu : r*a<r := by nlinarith [mul_pos hr (show 0<1-a by linarith)]
  by_cases hlow : t≤-r
  · rw [timeShift_lower hr ha0 ha1 hlow]
    constructor <;> intro h <;> linarith
  by_cases hupp : r≤t
  · rw [timeShift_upper hr ha0 ha1 hupp]
    constructor <;> intro h <;> linarith
  have ht : t∈Icc (-r) r := ⟨(not_le.mp hlow).le,(not_le.mp hupp).le⟩
  have htr : t/r∈Icc (-1) 1 :=
    ⟨(le_div_iff₀ hr).2 (by linarith [ht.1]),(div_le_iff₀ hr).2 (by linarith [ht.2])⟩
  rw [timeShift_on_interval hr a ht]
  have hd := unitMobius_den_pos ha0 ha1 htr
  have he : (0:ℝ)<unitMobius a (t/r) ↔ a<t/r := by
    rw [unitMobius,lt_div_iff₀ hd]
    simp only [zero_mul,sub_pos]
  rw [mul_pos_iff_of_pos_left hr,he,lt_div_iff₀ hr]
  constructor <;> intro h <;> nlinarith

theorem compactCollarShift_axis_nonneg (A : Type*) [TopologicalSpace A] {r : ℝ}
    (hr : 0<r) (k : A) (t : ℝ) :
    0≤(compactCollarShift A r hr ((k,t),0)).1.2 ↔ r/4≤t := by
  change 0≤timeShift r (collarParameter r 0) t ↔ _
  rw [collarParameter_zero,timeShift_nonneg_iff hr (by norm_num) (by norm_num)]
  congr 1
  ring

theorem compactCollarShift_axis_pos (A : Type*) [TopologicalSpace A] {r : ℝ}
    (hr : 0<r) (k : A) (t : ℝ) :
    0<(compactCollarShift A r hr ((k,t),0)).1.2 ↔ r/4<t := by
  change 0<timeShift r (collarParameter r 0) t ↔ _
  rw [collarParameter_zero,timeShift_pos_iff hr (by norm_num) (by norm_num)]
  congr 1
  ring

@[simp] theorem compactCollarShift_symm_zero (A : Type*) [TopologicalSpace A] {r : ℝ}
    (hr : 0<r) (k : A) : (compactCollarShift A r hr).symm ((k,0),0)=((k,r/4),0) := by
  change ((k,timeShift r (-collarParameter r 0) 0),0)=_
  rw [collarParameter_zero,timeShift_at_zero]
  congr 2
  ring

#print axioms timeShift_nonneg_iff
#print axioms compactCollarShift_axis_pos
end KnotHolonomy.ContractRevision20261109.SourceCompactShiftThreshold
