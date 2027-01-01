import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
An explicit compactly supported time homeomorphism, with inverse obtained
by changing only the parameter sign. This algebra is used on the SAME
actual sphere boundary tube; no collar or geometric extension is assumed.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
open Set Function Topology
namespace KnotHolonomy.ContractRevision20261109.SourceCompactMobiusTime

def unitMobius (a u : ℝ) : ℝ := (u-a)/(1-a*u)

theorem unitMobius_den_pos {a u : ℝ} (ha0 : -1<a) (ha1 : a<1) (hu : u∈Icc (-1) 1) :
    0<1-a*u := by
  by_cases ha : 0≤a
  · have h := mul_le_mul_of_nonneg_left hu.2 ha
    nlinarith
  · have h := mul_le_mul_of_nonpos_left hu.1 (le_of_not_ge ha)
    nlinarith

theorem unitMobius_mem {a u : ℝ} (ha0 : -1<a) (ha1 : a<1) (hu : u∈Icc (-1) 1) :
    unitMobius a u∈Icc (-1) 1 := by
  have hd := unitMobius_den_pos ha0 ha1 hu
  constructor
  · apply (le_div_iff₀ hd).2
    nlinarith [mul_nonneg (show 0≤1-a by linarith) (show 0≤1+u by linarith [hu.1])]
  · apply (div_le_iff₀ hd).2
    nlinarith [mul_nonneg (show 0≤1+a by linarith) (show 0≤1-u by linarith [hu.2])]

theorem unitMobius_inverse {a u : ℝ} (ha0 : -1<a) (ha1 : a<1) (hu : u∈Icc (-1) 1) :
    unitMobius (-a) (unitMobius a u)=u := by
  have hd := unitMobius_den_pos ha0 ha1 hu
  have hdn := unitMobius_den_pos (a := -a) (by linarith) (by linarith)
    (unitMobius_mem ha0 ha1 hu)
  apply (div_eq_iff hdn.ne').2
  have he : unitMobius a u * (1-a*u)=u-a := by
    exact div_mul_cancel₀ _ hd.ne'
  nlinarith [he]

theorem unitMobius_one {a : ℝ} (ha0 : -1<a) (ha1 : a<1) : unitMobius a 1=1 := by
  apply (div_eq_iff (unitMobius_den_pos ha0 ha1 (by simp)).ne').2
  ring

theorem unitMobius_neg_one {a : ℝ} (ha0 : -1<a) (ha1 : a<1) : unitMobius a (-1)=-1 := by
  apply (div_eq_iff (unitMobius_den_pos ha0 ha1 (by simp)).ne').2
  ring

@[simp] theorem unitMobius_zero_parameter (u : ℝ) : unitMobius 0 u=u := by simp [unitMobius]
@[simp] theorem unitMobius_at_zero (a : ℝ) : unitMobius a 0=-a := by simp [unitMobius]

theorem unitMobius_neg_ge {a u : ℝ} (ha : 0≤a) (ha1 : a<1) (hu : u∈Icc (-1) 1) :
    u≤unitMobius (-a) u := by
  have hd := unitMobius_den_pos (a := -a) (by linarith) (by linarith) hu
  apply (le_div_iff₀ hd).2
  have hl : 0≤1+u := by linarith [hu.1]
  have hr : 0≤1-u := by linarith [hu.2]
  have hs : 0≤1-u^2 := by nlinarith [mul_nonneg hl hr]
  nlinarith [mul_nonneg ha hs]

def unitClip (u : ℝ) : ℝ := max (-1) (min 1 u)

theorem unitClip_mem (u : ℝ) : unitClip u∈Icc (-1) 1 := by
  exact ⟨le_max_left _ _,max_le (by norm_num) (min_le_left _ _)⟩

theorem unitClip_eq {u : ℝ} (hu : u∈Icc (-1) 1) : unitClip u=u := by
  rw [unitClip,min_eq_right hu.2,max_eq_right hu.1]

theorem unitClip_lower {u : ℝ} (hu : u≤-1) : unitClip u=-1 := by
  rw [unitClip,min_eq_right (by linarith),max_eq_left hu]

theorem unitClip_upper {u : ℝ} (hu : 1≤u) : unitClip u=1 := by
  rw [unitClip,min_eq_left hu,max_eq_right (by norm_num)]

def timeShift (r a t : ℝ) : ℝ := t+r*(unitMobius a (unitClip (t/r))-unitClip (t/r))

theorem timeShift_on_interval {r t : ℝ} (hr : 0<r) (a : ℝ) (ht : t∈Icc (-r) r) :
    timeShift r a t=r*unitMobius a (t/r) := by
  have htr : t/r∈Icc (-1) 1 :=
    ⟨(le_div_iff₀ hr).2 (by linarith [ht.1]),(div_le_iff₀ hr).2 (by linarith [ht.2])⟩
  have hrt : r*(t/r)=t := by field_simp
  rw [timeShift,unitClip_eq htr,mul_sub,hrt]
  ring

theorem timeShift_lower {r t a : ℝ} (hr : 0<r) (ha0 : -1<a) (ha1 : a<1) (ht : t≤-r) :
    timeShift r a t=t := by
  have htr : t/r≤-1 := (div_le_iff₀ hr).2 (by linarith)
  simp only [timeShift,unitClip_lower htr,unitMobius_neg_one ha0 ha1,sub_self,mul_zero,add_zero]

theorem timeShift_upper {r t a : ℝ} (hr : 0<r) (ha0 : -1<a) (ha1 : a<1) (ht : r≤t) :
    timeShift r a t=t := by
  have htr : 1≤t/r := (le_div_iff₀ hr).2 (by linarith)
  simp only [timeShift,unitClip_upper htr,unitMobius_one ha0 ha1,sub_self,mul_zero,add_zero]

theorem timeShift_mem {r a t : ℝ} (hr : 0<r) (ha0 : -1<a) (ha1 : a<1)
    (ht : t∈Icc (-r) r) : timeShift r a t∈Icc (-r) r := by
  rw [timeShift_on_interval hr a ht]
  have hm := unitMobius_mem ha0 ha1
    (show t/r∈Icc (-1) 1 from
      ⟨(le_div_iff₀ hr).2 (by linarith [ht.1]),(div_le_iff₀ hr).2 (by linarith [ht.2])⟩)
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left hm.1 hr.le]
  · nlinarith [mul_le_mul_of_nonneg_left hm.2 hr.le]

theorem timeShift_inverse {r a : ℝ} (hr : 0<r) (ha0 : -1<a) (ha1 : a<1) (t : ℝ) :
    timeShift r (-a) (timeShift r a t)=t := by
  have hn0 : -1 < -a := by linarith
  have hn1 : -a < 1 := by linarith
  by_cases hl : t≤-r
  · rw [timeShift_lower hr ha0 ha1 hl,timeShift_lower hr hn0 hn1 hl]
  by_cases hu : r≤t
  · rw [timeShift_upper hr ha0 ha1 hu,timeShift_upper hr hn0 hn1 hu]
  have ht : t∈Icc (-r) r := ⟨(not_le.mp hl).le,(not_le.mp hu).le⟩
  rw [timeShift_on_interval hr (-a) (timeShift_mem hr ha0 ha1 ht),timeShift_on_interval hr a ht]
  have he : r*unitMobius a (t/r)/r=unitMobius a (t/r) := by field_simp
  rw [he,unitMobius_inverse ha0 ha1
    (show t/r∈Icc (-1) 1 from
      ⟨(le_div_iff₀ hr).2 (by linarith [ht.1]),(div_le_iff₀ hr).2 (by linarith [ht.2])⟩)]
  field_simp

@[simp] theorem timeShift_zero_parameter (r t : ℝ) : timeShift r 0 t=t := by
  simp [timeShift]

@[simp] theorem timeShift_at_zero (r a : ℝ) : timeShift r a 0= -r*a := by
  simp [timeShift,unitClip]

theorem timeShift_neg_ge {r a : ℝ} (hr : 0<r) (ha : 0≤a) (ha1 : a<1) (t : ℝ) :
    t≤timeShift r (-a) t := by
  have hm := unitMobius_neg_ge ha ha1 (unitClip_mem (t/r))
  dsimp only [timeShift]
  nlinarith [mul_nonneg hr.le (sub_nonneg.mpr hm)]

#print axioms timeShift_inverse
#print axioms timeShift_neg_ge
end KnotHolonomy.ContractRevision20261109.SourceCompactMobiusTime
