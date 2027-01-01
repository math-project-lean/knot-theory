import KnotHolonomy.ContractRevision20261109.SourceCompactMobiusTime
import Mathlib.Topology.Homeomorph.Defs
import Mathlib.Topology.Instances.Real.Lemmas

/-!
An explicit homeomorphism of the full actual collar coordinate space.
It fixes the complement of one compact product and has a continuous,
nonpositive time defect. Only the time coordinate is changed.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
open Set Function Topology
namespace KnotHolonomy.ContractRevision20261109.SourceCompactCollarShift
open SourceCompactMobiusTime

theorem continuous_unitClip : Continuous unitClip := by
  unfold unitClip
  fun_prop

theorem continuous_timeShift {Z : Type*} [TopologicalSpace Z] (r : ℝ)
    (a t : Z→ℝ) (ha : Continuous a) (ht : Continuous t)
    (ha0 : ∀z,-1<a z) (ha1 : ∀z,a z<1) :
    Continuous (fun z=>timeShift r (a z) (t z)) := by
  have hc : Continuous (fun z=>unitClip (t z/r)) :=
    continuous_unitClip.comp (ht.div_const r)
  have hd : ∀z,1-a z*unitClip (t z/r)≠0 :=
    fun z=>(unitMobius_den_pos (ha0 z) (ha1 z) (unitClip_mem _)).ne'
  exact ht.add (continuous_const.mul
    (((hc.sub ha).div (continuous_const.sub (ha.mul hc)) hd).sub hc))

def collarParameter (r b : ℝ) : ℝ := max 0 (1-|b|/r)/4

theorem collarParameter_nonneg (r b : ℝ) : 0≤collarParameter r b := by
  exact div_nonneg (le_max_left _ _) (by norm_num)

theorem collarParameter_le {r : ℝ} (hr : 0<r) (b : ℝ) : collarParameter r b≤1/4 := by
  have h : 0≤|b|/r := div_nonneg (abs_nonneg b) hr.le
  exact (div_le_div_iff_of_pos_right (by norm_num : (0:ℝ)<4)).2
    (max_le (by norm_num) (by linarith))

theorem collarParameter_lt {r : ℝ} (hr : 0<r) (b : ℝ) : collarParameter r b<1 :=
  lt_of_le_of_lt (collarParameter_le hr b) (by norm_num)

@[simp] theorem collarParameter_zero (r : ℝ) : collarParameter r 0=1/4 := by
  norm_num [collarParameter]

theorem collarParameter_outside {r b : ℝ} (hr : 0<r) (hb : r≤|b|) :
    collarParameter r b=0 := by
  have h : 1≤|b|/r := (le_div_iff₀ hr).2 (by simpa using hb)
  simp [collarParameter,max_eq_left (show 1-|b|/r≤0 by linarith)]

theorem continuous_collarParameter (r : ℝ) : Continuous (collarParameter r) := by
  unfold collarParameter
  fun_prop

def compactCollarShift (A : Type*) [TopologicalSpace A] (r : ℝ) (hr : 0<r) :
    ((A×ℝ)×ℝ)≃ₜ((A×ℝ)×ℝ) where
  toFun q := ((q.1.1,timeShift r (collarParameter r q.2) q.1.2),q.2)
  invFun q := ((q.1.1,timeShift r (-collarParameter r q.2) q.1.2),q.2)
  left_inv := by
    rintro ⟨⟨k,t⟩,b⟩
    dsimp only
    rw [timeShift_inverse hr
      (lt_of_lt_of_le (by norm_num : (-1:ℝ)<0) (collarParameter_nonneg r b))
      (collarParameter_lt hr b)]
  right_inv := by
    rintro ⟨⟨k,t⟩,b⟩
    dsimp only
    have h := timeShift_inverse hr
      (show -1 < -collarParameter r b by linarith [collarParameter_lt hr b])
      (show -collarParameter r b<1 by linarith [collarParameter_nonneg r b]) t
    simpa only [neg_neg] using congrArg (fun s=>((k,s),b)) h
  continuous_toFun := by
    have h := continuous_timeShift r (fun q : (A×ℝ)×ℝ=>collarParameter r q.2)
      (fun q=>q.1.2) ((continuous_collarParameter r).comp continuous_snd)
      continuous_fst.snd
      (fun q=>lt_of_lt_of_le (by norm_num) (collarParameter_nonneg r q.2))
      (fun q=>collarParameter_lt hr q.2)
    exact (continuous_fst.fst.prodMk h).prodMk continuous_snd
  continuous_invFun := by
    have h := continuous_timeShift r (fun q : (A×ℝ)×ℝ=> -collarParameter r q.2)
      (fun q=>q.1.2) (((continuous_collarParameter r).comp continuous_snd).neg)
      continuous_fst.snd
      (fun q=>by linarith [collarParameter_lt hr q.2])
      (fun q=>by linarith [collarParameter_nonneg r q.2])
    exact (continuous_fst.fst.prodMk h).prodMk continuous_snd

def collarSupport (A : Type*) (r : ℝ) : Set ((A×ℝ)×ℝ) :=
  {q | q.1.2∈Icc (-r) r ∧ q.2∈Icc (-r) r}

theorem collarSupport_isCompact (A : Type*) [TopologicalSpace A] [CompactSpace A]
    (r : ℝ) : IsCompact (collarSupport A r) := by
  have h := ((isCompact_univ : IsCompact (univ : Set A)).prod
    (isCompact_Icc : IsCompact (Icc (-r) r))).prod
    (isCompact_Icc : IsCompact (Icc (-r) r))
  convert h using 1 <;> ext q <;> simp [collarSupport]

theorem compactCollarShift_mem (A : Type*) [TopologicalSpace A] {r : ℝ}
    (hr : 0<r) (q : (A×ℝ)×ℝ) (hq : q∈collarSupport A r) :
    compactCollarShift A r hr q∈collarSupport A r := by
  exact ⟨timeShift_mem hr (lt_of_lt_of_le (by norm_num) (collarParameter_nonneg r q.2))
    (collarParameter_lt hr q.2) hq.1,hq.2⟩

theorem compactCollarShift_symm_mem (A : Type*) [TopologicalSpace A] {r : ℝ}
    (hr : 0<r) (q : (A×ℝ)×ℝ) (hq : q∈collarSupport A r) :
    (compactCollarShift A r hr).symm q∈collarSupport A r := by
  exact ⟨timeShift_mem hr
    (by linarith [collarParameter_lt hr q.2])
    (by linarith [collarParameter_nonneg r q.2]) hq.1,hq.2⟩

theorem compactCollarShift_fixed (A : Type*) [TopologicalSpace A] {r : ℝ}
    (hr : 0<r) (q : (A×ℝ)×ℝ) (hq : q∉collarSupport A r) :
    compactCollarShift A r hr q=q := by
  have ha0 : -1<collarParameter r q.2 :=
    lt_of_lt_of_le (by norm_num) (collarParameter_nonneg r q.2)
  have ha1 := collarParameter_lt hr q.2
  have ht : timeShift r (collarParameter r q.2) q.1.2=q.1.2 := by
    by_cases htime : q.1.2∈Icc (-r) r
    · have hb : r≤|q.2| := by
        by_contra h
        have hlt := abs_lt.mp (lt_of_not_ge h)
        exact hq ⟨htime,hlt.1.le,hlt.2.le⟩
      rw [collarParameter_outside hr hb,timeShift_zero_parameter]
    · by_cases hl : q.1.2≤-r
      · exact timeShift_lower hr ha0 ha1 hl
      · exact timeShift_upper hr ha0 ha1
          (by by_contra h;exact htime ⟨(not_le.mp hl).le,(not_le.mp h).le⟩)
  exact Prod.ext (Prod.ext rfl ht) rfl

theorem compactCollarShift_time_le (A : Type*) [TopologicalSpace A] {r : ℝ}
    (hr : 0<r) (q : (A×ℝ)×ℝ) : (compactCollarShift A r hr q).1.2≤q.1.2 := by
  have h := timeShift_neg_ge hr (collarParameter_nonneg r q.2)
    (collarParameter_lt hr q.2) (timeShift r (collarParameter r q.2) q.1.2)
  rw [timeShift_inverse hr
    (lt_of_lt_of_le (by norm_num) (collarParameter_nonneg r q.2))
    (collarParameter_lt hr q.2)] at h
  exact h

theorem compactCollarShift_symm_time_ge (A : Type*) [TopologicalSpace A] {r : ℝ}
    (hr : 0<r) (q : (A×ℝ)×ℝ) : q.1.2≤((compactCollarShift A r hr).symm q).1.2 :=
  timeShift_neg_ge hr (collarParameter_nonneg r q.2) (collarParameter_lt hr q.2) q.1.2

@[simp] theorem compactCollarShift_zero (A : Type*) [TopologicalSpace A] {r : ℝ}
    (hr : 0<r) (k : A) : compactCollarShift A r hr ((k,0),0)=((k,-r/4),0) := by
  change ((k,timeShift r (collarParameter r 0) 0),0)=_
  rw [collarParameter_zero,timeShift_at_zero]
  congr 2
  ring

def collarTimeDefect (A : Type*) [TopologicalSpace A] (r : ℝ) (hr : 0<r)
    (q : (A×ℝ)×ℝ) : ℝ := (compactCollarShift A r hr q).1.2-q.1.2

theorem continuous_collarTimeDefect (A : Type*) [TopologicalSpace A] {r : ℝ}
    (hr : 0<r) : Continuous (collarTimeDefect A r hr) :=
  (compactCollarShift A r hr).continuous.fst.snd.sub continuous_fst.snd

theorem collarTimeDefect_nonpos (A : Type*) [TopologicalSpace A] {r : ℝ}
    (hr : 0<r) (q : (A×ℝ)×ℝ) : collarTimeDefect A r hr q≤0 :=
  sub_nonpos.mpr (compactCollarShift_time_le A hr q)

theorem collarTimeDefect_outside (A : Type*) [TopologicalSpace A] {r : ℝ}
    (hr : 0<r) (q : (A×ℝ)×ℝ) (hq : q∉collarSupport A r) :
    collarTimeDefect A r hr q=0 := by
  simp only [collarTimeDefect,compactCollarShift_fixed A hr q hq,sub_self]

#print axioms compactCollarShift
#print axioms compactCollarShift_fixed
#print axioms compactCollarShift_time_le
end KnotHolonomy.ContractRevision20261109.SourceCompactCollarShift
