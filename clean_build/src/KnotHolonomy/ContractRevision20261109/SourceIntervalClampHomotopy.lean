import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith

/-! The exact monotone collar clamp homotopy with compact support in its time interval. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
open Set Function Topology
namespace KnotHolonomy.ContractRevision20261109.SourceIntervalClampHomotopy

abbrev ClampTime := Icc (0:ℝ) 1

def clampTime (c : ℝ) (s : ClampTime) (t : ℝ) : ℝ := (1-s.val)*t+s.val*max t c

theorem clampTime_ge (c : ℝ) (s : ClampTime) (t : ℝ) : t≤clampTime c s t := by
  unfold clampTime
  nlinarith [mul_nonneg s.property.1 (sub_nonneg.mpr (le_max_left t c))]

theorem clampTime_le_max (c : ℝ) (s : ClampTime) (t : ℝ) : clampTime c s t≤max t c := by
  unfold clampTime
  nlinarith [mul_nonneg (sub_nonneg.mpr s.property.2) (sub_nonneg.mpr (le_max_left t c))]

theorem clampTime_fixed (c : ℝ) (s : ClampTime) (t : ℝ) (ht : c≤t) : clampTime c s t=t := by
  rw [clampTime,max_eq_left ht]
  ring

@[simp] theorem clampTime_zero (c t : ℝ) : clampTime c (⟨0,by norm_num⟩ : ClampTime) t=t := by
  simp [clampTime]

@[simp] theorem clampTime_one (c t : ℝ) : clampTime c (⟨1,by norm_num⟩ : ClampTime) t=max t c := by
  simp [clampTime]

theorem clampTime_continuous (c : ℝ) : Continuous (fun q : ClampTime×ℝ=>clampTime c q.1 q.2) := by
  unfold clampTime
  fun_prop

def clampInterval (w c : ℝ) (hc : c≤w) (s : ClampTime) (t : Icc (0:ℝ) w) : Icc (0:ℝ) w :=
  ⟨clampTime c s t.val,t.property.1.trans (clampTime_ge c s t.val),
    (clampTime_le_max c s t.val).trans (max_le t.property.2 hc)⟩

theorem clampInterval_continuous (w c : ℝ) (hc : c≤w) :
    Continuous (fun q : ClampTime×Icc (0:ℝ) w=>clampInterval w c hc q.1 q.2) := by
  apply Continuous.subtype_mk
  exact (clampTime_continuous c).comp
    (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))

theorem clampInterval_lt {w c : ℝ} (hc : c<w) (s : ClampTime) (t : Icc (0:ℝ) w)
    (ht : t.val<w) : (clampInterval w c hc.le s t).val<w :=
  lt_of_le_of_lt (clampTime_le_max c s t.val) (max_lt ht hc)

def coordinateClamp (A : Type*) (w c : ℝ) (hc : c≤w) (s : ClampTime)
    (q : A×Icc (0:ℝ) w) : A×Icc (0:ℝ) w := (q.1,clampInterval w c hc s q.2)

theorem coordinateClamp_continuous (A : Type*) [TopologicalSpace A]
    (w c : ℝ) (hc : c≤w) :
    Continuous (fun q : ClampTime×(A×Icc (0:ℝ) w)=>coordinateClamp A w c hc q.1 q.2) :=
  continuous_snd.fst.prodMk ((clampInterval_continuous w c hc).comp
    (continuous_fst.prodMk continuous_snd.snd))

theorem coordinateClamp_zero (A : Type*) (w c : ℝ) (hc : c≤w) (q : A×Icc (0:ℝ) w) :
    coordinateClamp A w c hc ⟨0,by norm_num⟩ q=q := by
  apply Prod.ext
  · rfl
  · apply Subtype.ext
    exact clampTime_zero c q.2.val

theorem coordinateClamp_fixed (A : Type*) (w c : ℝ) (hc : c≤w)
    (s : ClampTime) (q : A×Icc (0:ℝ) w) (hq : c≤q.2.val) :
    coordinateClamp A w c hc s q=q := by
  apply Prod.ext
  · rfl
  · apply Subtype.ext
    exact clampTime_fixed c s q.2.val hq

theorem coordinateClamp_mem_initial (A : Type*) (w c : ℝ) (hc : c≤w)
    (s : ClampTime) (q : A×Icc (0:ℝ) w) (hq : q.2.val≤c) :
    (coordinateClamp A w c hc s q).2.val≤c := by
  have h := clampTime_le_max c s q.2.val
  rwa [max_eq_right hq] at h

theorem coordinateClamp_endpoint_ge (A : Type*) (w c : ℝ) (hc : c≤w)
    (q : A×Icc (0:ℝ) w) : c≤(coordinateClamp A w c hc ⟨1,by norm_num⟩ q).2.val := by
  change c≤clampTime c ⟨1,by norm_num⟩ q.2.val
  rw [clampTime_one]
  exact le_max_right _ _

#print axioms coordinateClamp_continuous
#print axioms coordinateClamp_endpoint_ge
end KnotHolonomy.ContractRevision20261109.SourceIntervalClampHomotopy
