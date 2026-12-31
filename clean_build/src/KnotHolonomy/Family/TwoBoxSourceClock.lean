import KnotHolonomy.Family.TwoBoxFamilyCoordinates
import KnotHolonomy.Family.PeriodicCircleCurve
import KnotHolonomy.Geometry.RegularArcClock
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# The actual positive source clock of the two concrete eight-piece curves

Four actual connector bumps correct the constant box density. The resulting
periodic density has a genuine seam collar. This clock is not arclength.
-/
noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped Manifold ContDiff BigOperators
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
local instance : Fact (Module.finrank ℝ ℂ=1+1) := finrank_real_complex_fact'

namespace KnotHolonomy.Family.TwoBoxSourceClock
open DoubleTwistLayout TwoBoxFamilyCoordinates
open KnotHolonomy.Geometry.RegularArcClock

/-- Literal smooth connector bump, with endpoint collars of length 1/8. -/
def connectorBump (d s : ℝ) : ℝ :=
  Real.smoothTransition (8*s-1) * Real.smoothTransition (8*(d-s)-1)

theorem connectorBump_smooth (d : ℝ) : ContDiff ℝ ∞ (connectorBump d) := by
  unfold connectorBump
  fun_prop

theorem connectorBump_nonneg (d s : ℝ) : 0 ≤ connectorBump d s :=
  mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)

theorem connectorBump_le_one (d s : ℝ) : connectorBump d s ≤ 1 := by
  exact (mul_le_mul_of_nonneg_right (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _)).trans
    (by simpa using Real.smoothTransition.le_one (8*(d-s)-1))

theorem connectorBump_zero_left (d : ℝ) {s : ℝ} (hs : s ≤ 1/8) :
    connectorBump d s = 0 := by
  rw [connectorBump, Real.smoothTransition.zero_of_nonpos (by linarith)]
  simp

theorem connectorBump_zero_right (d : ℝ) {s : ℝ} (hs : d-1/8 ≤ s) :
    connectorBump d s = 0 := by
  rw [connectorBump, Real.smoothTransition.zero_of_nonpos (by linarith : 8*(d-s)-1 ≤ 0)]
  simp

theorem connectorBump_one (d : ℝ) {s : ℝ} (hs : s ∈ Icc (1/4 : ℝ) (d-1/4)) :
    connectorBump d s = 1 := by
  rw [connectorBump, Real.smoothTransition.one_of_one_le (by linarith [hs.1]),
    Real.smoothTransition.one_of_one_le (by linarith [hs.2])]
  norm_num

/-- The actual integral; no prescribed integral is an input. -/
def connectorIntegral (d : ℝ) : ℝ := ∫ s in (0 : ℝ)..d, connectorBump d s

theorem connectorIntegral_bounds {d : ℝ} (hd : 4 ≤ d) :
    d-1/2 ≤ connectorIntegral d ∧ connectorIntegral d ≤ d := by
  have h0 : 0 ≤ d := by linarith
  have hi : IntervalIntegrable (connectorBump d) volume 0 d :=
    (connectorBump_smooth d).continuous.intervalIntegrable 0 d
  have hone : (∫ s in (1/4 : ℝ)..d-1/4, connectorBump d s) = d-1/2 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (1 : ℝ))]
    · simp; ring
    · rw [uIcc_of_le (by linarith : (1/4 : ℝ) ≤ d-1/4)]
      intro s hs
      exact connectorBump_one d hs
  constructor
  · rw [← hone]
    exact intervalIntegral.integral_mono_interval (by norm_num) (by linarith)
      (by linarith) (Eventually.of_forall fun s => connectorBump_nonneg d s) hi
  · have hh := intervalIntegral.integral_mono h0 hi
      (continuous_const.intervalIntegrable 0 d : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) volume 0 d)
      (fun s => connectorBump_le_one d s)
    simpa [connectorIntegral] using hh

theorem connectorIntegral_pos {d : ℝ} (hd : 4 ≤ d) : 0 < connectorIntegral d := by
  linarith [(connectorIntegral_bounds hd).1]

/-- Literal coefficient that changes this connector's integral to its target length. -/
def connectorCoefficient (W d l : ℝ) : ℝ := (l-d/W)/connectorIntegral d

theorem connectorDensity_pos {W d l : ℝ} (hW : 2 ≤ W) (hd : 4 ≤ d) (hl : 2 ≤ l)
    (s : ℝ) : 0 < 1/W + connectorCoefficient W d l * connectorBump d s := by
  have hWp : 0 < W := by linarith
  have hB := connectorIntegral_pos hd
  have hbounds := connectorIntegral_bounds hd
  have hβ0 := connectorBump_nonneg d s
  have hβ1 := connectorBump_le_one d s
  by_cases hc : 0 ≤ connectorCoefficient W d l
  · exact add_pos_of_pos_of_nonneg (one_div_pos.mpr hWp) (mul_nonneg hc hβ0)
  · have hc' : connectorCoefficient W d l ≤ 0 := (lt_of_not_ge hc).le
    have hb : connectorCoefficient W d l ≤ connectorCoefficient W d l * connectorBump d s := by
      nlinarith
    have hbase : 0 < 1/W + connectorCoefficient W d l := by
      rw [connectorCoefficient]
      apply (mul_pos_iff_of_pos_right hB).mp
      have heq : (1/W+(l-d/W)/connectorIntegral d)*connectorIntegral d =
          (W*l-d+connectorIntegral d)/W := by
        field_simp [hWp.ne',hB.ne']
        ring
      rw [heq]
      have hWl : 4 ≤ W*l := by
        have hh := mul_le_mul hW hl (by norm_num : (0 : ℝ) ≤ 2) hWp.le
        norm_num at hh
        exact hh
      have hmul : 0 < W*l-d+connectorIntegral d := by linarith [hbounds.1]
      exact div_pos hmul hWp
    linarith

/-- Starts of the four actual odd pieces in the frozen eight-piece dictionary. -/
def connectorStart (m : ℕ) : Fin 4 → ℝ :=
  ![width m,3*width m+10,4*width m+14,6*width m+24]

def connectorLength (m : ℕ) : Fin 4 → ℝ :=
  ![width m+10,4,width m+10,2*width m+26]

def targetLength : Fin 4 → ℝ := ![2,2,10,10]

def newBoxStart : Fin 4 → ℝ := ![0,3,6,17]

theorem connectorLength_ge_four (m : ℕ) (j : Fin 4) : 4 ≤ connectorLength m j := by
  have hw := width_ge_two m
  fin_cases j <;> norm_num [connectorLength] <;> linarith

theorem targetLength_ge_two (j : Fin 4) : 2 ≤ targetLength j := by
  fin_cases j <;> norm_num [targetLength]

theorem connectorStart_nonneg (m : ℕ) (j : Fin 4) : 0 ≤ connectorStart m j := by
  have hw := width_ge_two m
  fin_cases j <;> norm_num [connectorStart] <;> linarith

theorem connectorStart_end_le_period (m : ℕ) (j : Fin 4) :
    connectorStart m j + connectorLength m j ≤ period m := by
  have hw := width_ge_two m
  fin_cases j <;> norm_num [connectorStart,connectorLength,period] <;> linarith

def shiftedBump (m : ℕ) (j : Fin 4) (t : ℝ) : ℝ :=
  connectorBump (connectorLength m j) (t-connectorStart m j)

theorem shiftedBump_smooth (m : ℕ) (j : Fin 4) : ContDiff ℝ ∞ (shiftedBump m j) :=
  (connectorBump_smooth _).comp (contDiff_id.sub contDiff_const)

theorem shiftedBump_zero_of_outside (m : ℕ) (j : Fin 4) {t : ℝ}
    (ht : t ≤ connectorStart m j ∨ connectorStart m j+connectorLength m j ≤ t) :
    shiftedBump m j t = 0 := by
  rcases ht with ht | ht
  · exact connectorBump_zero_left _ (by linarith)
  · exact connectorBump_zero_right _ (by linarith)

theorem shiftedBump_nonzero_mem (m : ℕ) (j : Fin 4) {t : ℝ}
    (ht : shiftedBump m j t ≠ 0) :
    t ∈ Ioo (connectorStart m j) (connectorStart m j+connectorLength m j) := by
  constructor
  · by_contra h
    exact ht (shiftedBump_zero_of_outside m j (Or.inl (not_lt.mp h)))
  · by_contra h
    exact ht (shiftedBump_zero_of_outside m j (Or.inr (not_lt.mp h)))

theorem shiftedBump_disjoint (m : ℕ) {j k : Fin 4} (hjk : j ≠ k) {t : ℝ}
    (ht : shiftedBump m j t ≠ 0) : shiftedBump m k t = 0 := by
  by_contra hk
  have hjmem := shiftedBump_nonzero_mem m j ht
  have hkmem := shiftedBump_nonzero_mem m k hk
  have hw := width_ge_two m
  fin_cases j <;> fin_cases k <;>
    norm_num [connectorStart,connectorLength] at hjmem hkmem
  all_goals first | exact hjk rfl | linarith [hjmem.1,hjmem.2,hkmem.1,hkmem.2]

/-- Constant box density plus the four actual connector corrections on ℝ. -/
def rawDensity (m : ℕ) (t : ℝ) : ℝ := 1/width m +
  ∑ j : Fin 4, connectorCoefficient (width m) (connectorLength m j) (targetLength j) * shiftedBump m j t

theorem rawDensity_smooth (m : ℕ) : ContDiff ℝ ∞ (rawDensity m) := by
  apply contDiff_const.add
  apply ContDiff.sum
  intro j _
  exact contDiff_const.mul (shiftedBump_smooth m j)

theorem rawDensity_pos (m : ℕ) (t : ℝ) : 0 < rawDensity m t := by
  by_cases hz : ∀ j, shiftedBump m j t = 0
  · simpa [rawDensity,hz] using width_positive m
  · obtain ⟨j,hj⟩ := not_forall.mp hz
    have hsum : (∑ k : Fin 4,
        connectorCoefficient (width m) (connectorLength m k) (targetLength k)*shiftedBump m k t) =
        connectorCoefficient (width m) (connectorLength m j) (targetLength j)*shiftedBump m j t := by
      apply Finset.sum_eq_single j
      · intro k _ hkj
        rw [shiftedBump_disjoint m (Ne.symm hkj) hj,mul_zero]
      · simp
    rw [rawDensity,hsum]
    exact connectorDensity_pos (width_ge_two m) (connectorLength_ge_four m j)
      (targetLength_ge_two j) (t-connectorStart m j)

theorem rawDensity_seam (m : ℕ) {t : ℝ} (ht : t ∈ Ioo (-1/8 : ℝ) (1/8)) :
    rawDensity m (t+period m) = rawDensity m t := by
  have hzero : ∀ j : Fin 4, shiftedBump m j t = 0 ∧ shiftedBump m j (t+period m)=0 := by
    intro j
    have hw := width_ge_two m
    constructor
    · apply connectorBump_zero_left
      fin_cases j <;> norm_num [connectorStart,shiftedBump] <;> linarith [ht.2]
    · apply connectorBump_zero_right
      fin_cases j <;> norm_num [connectorStart,connectorLength,shiftedBump,period] <;> linarith [ht.1]
  simp [rawDensity,fun j => (hzero j).1,fun j => (hzero j).2]

/-- Actual periodic density, including a proved two-sided smooth seam. -/
def density (m : ℕ) : ℝ → ℝ := PeriodicCircleCurve.periodize (period_pos m) (rawDensity m)

theorem density_periodic (m : ℕ) : Function.Periodic (density m) (period m) :=
  PeriodicCircleCurve.periodize_periodic _ _

theorem density_smooth (m : ℕ) : ContDiff ℝ ∞ (density m) :=
  PeriodicCircleCurve.periodize_contDiff (period_pos m) (rawDensity_smooth m)
    (by norm_num : (0 : ℝ)<1/8) (fun _ ht => rawDensity_seam m (by simpa only [neg_div] using ht))

theorem density_pos (m : ℕ) (t : ℝ) : 0 < density m t := rawDensity_pos m _

/-- Actual integral clock. -/
def clock (m : ℕ) : ℝ → ℝ := speedClock (density m) 0

theorem clock_smooth (m : ℕ) : ContDiff ℝ ∞ (clock m) :=
  speedClock_smooth _ (density_smooth m) _

theorem clock_hasDerivAt (m : ℕ) (t : ℝ) : HasDerivAt (clock m) (density m t) t :=
  speedClock_hasDerivAt _ (density_smooth m).continuous _ _

theorem clock_deriv (m : ℕ) (t : ℝ) : deriv (clock m) t = density m t :=
  (clock_hasDerivAt m t).deriv

theorem clock_deriv_pos (m : ℕ) (t : ℝ) : 0 < deriv (clock m) t := by
  rw [clock_deriv]; exact density_pos m t

theorem clock_strictMono (m : ℕ) : StrictMono (clock m) :=
  speedClock_strictMono _ (density_smooth m).continuous (density_pos m) _

@[simp] theorem clock_zero (m : ℕ) : clock m 0 = 0 := by simp [clock]

/-- The bump integral below its support is literally zero. -/
theorem connectorBump_integral_before (d a b : ℝ) (ha : a ≤ 0) (hb : b ≤ 0) :
    (∫ s in a..b, connectorBump d s) = 0 := by
  rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ))]
  · simp
  · intro s hs
    exact connectorBump_zero_left _ (by
      have hupper : s ≤ max a b := hs.2
      have hh : max a b ≤ 0 := max_le ha hb
      linarith)

/-- The bump integral above its support is literally zero. -/
theorem connectorBump_integral_after (d a b : ℝ) (ha : d ≤ a) (hb : d ≤ b) :
    (∫ s in a..b, connectorBump d s) = 0 := by
  rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ))]
  · simp
  · intro s hs
    exact connectorBump_zero_right _ (by
      have hlower : min a b ≤ s := hs.1
      have hh : d ≤ min a b := le_min ha hb
      linarith)

theorem shiftedBump_integral_before (m : ℕ) (j : Fin 4) {t : ℝ}
    (ht : t ≤ connectorStart m j) : (∫ s in (0 : ℝ)..t, shiftedBump m j s) = 0 := by
  unfold shiftedBump
  rw [intervalIntegral.integral_comp_sub_right]
  exact connectorBump_integral_before _ _ _
    (by linarith [connectorStart_nonneg m j]) (by linarith)

theorem shiftedBump_integral_full (m : ℕ) (j : Fin 4) {t : ℝ}
    (ht : connectorStart m j+connectorLength m j ≤ t) :
    (∫ s in (0 : ℝ)..t, shiftedBump m j s) = connectorIntegral (connectorLength m j) := by
  unfold shiftedBump
  rw [intervalIntegral.integral_comp_sub_right]
  have hi : ∀ a b : ℝ, IntervalIntegrable (connectorBump (connectorLength m j)) volume a b :=
    fun a b => (connectorBump_smooth _).continuous.intervalIntegrable a b
  have h1 := intervalIntegral.integral_add_adjacent_intervals
    (hi (-connectorStart m j) 0) (hi 0 (connectorLength m j))
  have h2 := intervalIntegral.integral_add_adjacent_intervals
    (hi (-connectorStart m j) (connectorLength m j))
    (hi (connectorLength m j) (t-connectorStart m j))
  rw [connectorBump_integral_before _ _ _ (by linarith [connectorStart_nonneg m j]) le_rfl] at h1
  rw [connectorBump_integral_after _ _ _ le_rfl (by linarith)] at h2
  simp only [zero_sub,zero_add,add_zero] at h1 h2 ⊢
  exact h2.symm.trans h1.symm

/-- Integral of the actual unperiodized four-bump density. -/
def rawClock (m : ℕ) : ℝ → ℝ := speedClock (rawDensity m) 0

theorem rawClock_formula (m : ℕ) (t : ℝ) :
    rawClock m t = t/width m + ∑ j : Fin 4,
      connectorCoefficient (width m) (connectorLength m j) (targetLength j) *
        (∫ s in (0 : ℝ)..t, shiftedBump m j s) := by
  have hsum : IntervalIntegrable (fun u => ∑ j : Fin 4,
      connectorCoefficient (width m) (connectorLength m j) (targetLength j)*shiftedBump m j u) volume 0 t :=
    (ContDiff.continuous (by
      apply ContDiff.sum
      intro j _
      exact contDiff_const.mul (shiftedBump_smooth m j) : ContDiff ℝ ∞ _)).intervalIntegrable 0 t
  have hsi : (∫ u in (0 : ℝ)..t,∑ j : Fin 4,
      connectorCoefficient (width m) (connectorLength m j) (targetLength j)*shiftedBump m j u)=
      ∑ j : Fin 4,∫ u in (0 : ℝ)..t,
        connectorCoefficient (width m) (connectorLength m j) (targetLength j)*shiftedBump m j u :=
    intervalIntegral.integral_finsetSum (s := Finset.univ)
      (f := fun j u => connectorCoefficient (width m) (connectorLength m j) (targetLength j)*shiftedBump m j u)
      (fun j _ => (continuous_const.mul (shiftedBump_smooth m j).continuous).intervalIntegrable 0 t)
  unfold rawClock speedClock rawDensity
  rw [intervalIntegral.integral_add (continuous_const.intervalIntegrable 0 t) hsum,hsi]
  simp [div_eq_mul_inv,mul_comm]

/-- Actual normalization by the computed nonzero integral. -/
theorem connectorCoefficient_mul_integral (W d l : ℝ) (hd : 4 ≤ d) :
    connectorCoefficient W d l*connectorIntegral d=l-d/W := by
  exact div_mul_cancel₀ _ (connectorIntegral_pos hd).ne'

theorem rawClock_period (m : ℕ) : rawClock m (period m) = 28 := by
  rw [rawClock_formula]
  have hfull : ∀ j : Fin 4, (∫ s in (0 : ℝ)..period m, shiftedBump m j s) =
      connectorIntegral (connectorLength m j) := fun j =>
    shiftedBump_integral_full m j (connectorStart_end_le_period m j)
  simp only [hfull,connectorCoefficient_mul_integral _ _ _ (connectorLength_ge_four m _)]
  norm_num [Fin.sum_univ_four,connectorLength,targetLength,period]
  field_simp [width_nonzero m]
  ring

theorem rawClock_box (m : ℕ) (k : Fin 4) {t : ℝ}
    (ht : t ∈ Icc (boxStart m k) (boxStart m k+width m)) :
    rawClock m t = newBoxStart k+(t-boxStart m k)/width m := by
  have hv : ∀ j : Fin 4, (∫ s in (0 : ℝ)..t, shiftedBump m j s) =
      if j<k then connectorIntegral (connectorLength m j) else 0 := by
    intro j
    have hw := width_ge_two m
    by_cases hjk : j<k
    · rw [ite_eq_left hjk]
      apply shiftedBump_integral_full
      fin_cases j <;> fin_cases k <;> norm_num at hjk <;>
        norm_num [connectorStart,connectorLength,boxStart] at ht ⊢ <;> linarith [ht.1]
    · rw [ite_eq_right hjk]
      apply shiftedBump_integral_before
      fin_cases j <;> fin_cases k <;> norm_num at hjk <;>
        norm_num [connectorStart,connectorLength,boxStart] at ht ⊢ <;> linarith [ht.2]
  rw [rawClock_formula]
  have hc : ∀ j : Fin 4,
      connectorCoefficient (width m) (connectorLength m j) (targetLength j)*
        (∫ s in (0 : ℝ)..t,shiftedBump m j s)=
      if j<k then targetLength j-connectorLength m j/width m else 0 := by
    intro j
    rw [hv]
    split_ifs
    · exact connectorCoefficient_mul_integral _ _ _ (connectorLength_ge_four m j)
    · simp
  simp only [hc]
  fin_cases k <;> norm_num [Fin.sum_univ_four,newBoxStart,connectorLength,targetLength,boxStart]
  <;> field_simp [width_nonzero m] <;> ring

theorem density_eq_rawDensity (m : ℕ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) (period m)) :
    density m t = rawDensity m t := by
  rcases ht.2.eq_or_lt with h | h
  · subst t
    rw [show period m=0+period m by simp,(density_periodic m) 0]
    have he := rawDensity_seam m (t := 0) (by norm_num)
    simpa only [zero_add,density] using
      (PeriodicCircleCurve.periodize_eq_on_Ico (period_pos m) (rawDensity m)
        ⟨le_rfl,period_pos m⟩).trans he.symm
  · exact PeriodicCircleCurve.periodize_eq_on_Ico _ _ ⟨ht.1,h⟩

theorem clock_eq_rawClock (m : ℕ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) (period m)) :
    clock m t = rawClock m t := by
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le ht.1]
  intro s hs
  exact density_eq_rawDensity m ⟨hs.1,hs.2.trans ht.2⟩

theorem clock_period (m : ℕ) : clock m (period m) = 28 := by
  rw [clock_eq_rawClock m ⟨(period_pos m).le,le_rfl⟩,rawClock_period]

/-- Additive periodicity of the actual integral, at every real clock value. -/
theorem clock_add_period (m : ℕ) (t : ℝ) : clock m (t+period m) = clock m t+28 := by
  have hh := intervalIntegral.integral_add_adjacent_intervals
    ((density_smooth m).continuous.intervalIntegrable 0 t : IntervalIntegrable (density m) volume 0 t)
    ((density_smooth m).continuous.intervalIntegrable t (t+period m) : IntervalIntegrable (density m) volume t (t+period m))
  rw [(density_periodic m).intervalIntegral_add_eq t 0] at hh
  have hp : (∫ s in (0 : ℝ)..0+period m,density m s)=28 := by
    simpa only [zero_add,clock,speedClock] using clock_period m
  rw [hp] at hh
  exact hh.symm

/-- Actual affine clock identity on every entire closed box interval. -/
theorem clock_box (m : ℕ) (k : Fin 4) {t : ℝ}
    (ht : t ∈ Icc (boxStart m k) (boxStart m k+width m)) :
    clock m t = newBoxStart k+(t-boxStart m k)/width m := by
  have hp := width_positive m
  have h0 : 0 ≤ t := (by fin_cases k <;> norm_num [boxStart] <;>
    linarith [width_ge_two m] : 0 ≤ boxStart m k).trans ht.1
  have hP : t ≤ period m := by
    have hw := width_ge_two m
    fin_cases k <;> norm_num [boxStart,period] at ht ⊢ <;> linarith [ht.2]
  rw [clock_eq_rawClock m ⟨h0,hP⟩]
  exact rawClock_box m k ht

/-- The literal old and new physical clocks agree after integration, endpoints included. -/
theorem clock_oldBoxClock (m : ℕ) (p i : Fin 2) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    clock m (oldBoxClock m p i s)=newBoxClock p i s := by
  rw [clock_box m _ (oldBoxClock_mem_box m p i hs),oldBoxClock_affine]
  fin_cases p <;> fin_cases i <;>
    norm_num [newBoxStart,newBoxClock,DoubleTwistCrossingIndex.physicalBoxTraversal,boxOrientation]
  <;> field_simp [width_nonzero m] <;> ring

/-- Actual target starts of the four connector intervals. -/
def targetStart : Fin 4 → ℝ := ![1,4,7,18]

theorem connectorStart_eq_boxEnd (m : ℕ) (j : Fin 4) :
    connectorStart m j=boxStart m j+width m := by
  fin_cases j <;> norm_num [connectorStart,boxStart] <;> ring

theorem targetStart_eq_boxEnd (j : Fin 4) : targetStart j=newBoxStart j+1 := by
  fin_cases j <;> norm_num [targetStart,newBoxStart]

theorem clock_boxStart (m : ℕ) (j : Fin 4) : clock m (boxStart m j)=newBoxStart j := by
  have hh := clock_box m j (t := boxStart m j)
    ⟨le_rfl,le_add_of_nonneg_right (width_positive m).le⟩
  simpa using hh

theorem clock_connectorStart (m : ℕ) (j : Fin 4) :
    clock m (connectorStart m j)=targetStart j := by
  rw [connectorStart_eq_boxEnd]
  rw [clock_box m j ⟨le_add_of_nonneg_right (width_positive m).le,le_rfl⟩]
  simp [targetStart_eq_boxEnd,width_nonzero m]

theorem clock_connectorEnd (m : ℕ) (j : Fin 4) :
    clock m (connectorStart m j+connectorLength m j)=targetStart j+targetLength j := by
  fin_cases j
  · convert clock_boxStart m 1 using 1 <;> norm_num [connectorStart,connectorLength,boxStart,newBoxStart,targetStart,targetLength]
    congr 1
    ring
  · convert clock_boxStart m 2 using 1 <;> norm_num [connectorStart,connectorLength,boxStart,newBoxStart,targetStart,targetLength]
    congr 1
    ring
  · convert clock_boxStart m 3 using 1 <;> norm_num [connectorStart,connectorLength,boxStart,newBoxStart,targetStart,targetLength]
    congr 1
    ring
  · convert clock_period m using 1 <;> norm_num [connectorStart,connectorLength,period,targetStart,targetLength]
    congr 1
    ring

/-- Actual integrals of each whole connector, with no integral normalization input. -/
theorem density_connector_integral (m : ℕ) (j : Fin 4) :
    (∫ t in connectorStart m j..connectorStart m j+connectorLength m j,density m t)=targetLength j := by
  rw [← speedClock_sub _ (density_smooth m).continuous 0,
    show speedClock (density m) 0=clock m from rfl,clock_connectorEnd,clock_connectorStart]
  ring

/-- The entire literal eight-piece endpoint dictionary. -/
theorem clock_edgeTime (m : ℕ) (j : Fin 9) :
    clock m (edgeTime m j)=![0,1,3,4,6,7,17,18,28] j := by
  fin_cases j
  · simp [edgeTime]
  · simpa [edgeTime,connectorStart,targetStart] using clock_connectorStart m 0
  · simpa [edgeTime,boxStart,newBoxStart] using clock_boxStart m 1
  · simpa [edgeTime,connectorStart,targetStart] using clock_connectorStart m 1
  · simpa [edgeTime,boxStart,newBoxStart] using clock_boxStart m 2
  · simpa [edgeTime,connectorStart,targetStart] using clock_connectorStart m 2
  · simpa [edgeTime,boxStart,newBoxStart] using clock_boxStart m 3
  · simpa [edgeTime,connectorStart,targetStart] using clock_connectorStart m 3
  · simpa [edgeTime] using clock_period m

theorem clock_add_nat_period (m : ℕ) (t : ℝ) (n : ℕ) :
    clock m (t+(n : ℝ)*period m)=clock m t+(n : ℝ)*28 := by
  induction n with
  | zero => simp
  | succ n hn =>
    rw [Nat.cast_add,Nat.cast_one,add_mul]
    rw [show t+((n : ℝ)*period m+1*period m)=(t+(n : ℝ)*period m)+period m by ring,
      clock_add_period,hn]
    ring

theorem clock_add_zsmul_period (m : ℕ) (t : ℝ) (n : ℤ) :
    clock m (t+n • period m)=clock m t+n • (28 : ℝ) := by
  cases n with
  | ofNat n => simpa [zsmul_eq_mul] using clock_add_nat_period m t n
  | negSucc n =>
    have hh := clock_add_nat_period m (t-((n+1 : ℕ) : ℝ)*period m) (n+1)
    simp only [sub_add_cancel] at hh
    simp only [zsmul_eq_mul,Int.cast_negSucc,Nat.cast_add,Nat.cast_one] at hh ⊢
    have ht : t+(-((n : ℝ)+1))*period m=t-((n : ℝ)+1)*period m := by ring
    rw [ht]
    linarith

/-- Onto-ness comes from the actual additive period and the IVT. -/
theorem clock_surjective (m : ℕ) : Function.Surjective (clock m) := by
  intro y
  obtain ⟨n,hn⟩ := exists_nat_gt (|y|/28)
  have hb : |y| < (n : ℝ)*28 := (div_lt_iff₀ (by norm_num : (0 : ℝ)<28)).mp hn
  have hplus : clock m ((n : ℝ)*period m)=(n : ℝ)*28 := by
    simpa using clock_add_nat_period m 0 n
  have hminus : clock m (-((n : ℝ)*period m))=-((n : ℝ)*28) := by
    have hh := clock_add_nat_period m (-((n : ℝ)*period m)) n
    simp only [neg_add_cancel,clock_zero] at hh
    linarith
  apply mem_range_of_exists_le_of_exists_ge (clock_smooth m).continuous
  · refine ⟨-((n : ℝ)*period m),?_⟩
    rw [hminus]
    linarith [neg_le_abs y]
  · refine ⟨(n : ℝ)*period m,?_⟩
    rw [hplus]
    linarith [le_abs_self y]

/-- The genuine homeomorphism of the actual integrated clock. -/
def realClockHomeomorph (m : ℕ) : ℝ ≃ₜ ℝ :=
  (Equiv.ofBijective (clock m) ⟨(clock_strictMono m).injective,clock_surjective m⟩).toHomeomorphOfContinuousOpen (clock_smooth m).continuous
      (speedClock_isOpenMap _ (density_smooth m) (density_pos m) 0)

@[simp] theorem realClockHomeomorph_apply (m : ℕ) (t : ℝ) :
    realClockHomeomorph m t=clock m t := rfl

theorem realClockHomeomorph_symm_smooth (m : ℕ) :
    ContDiff ℝ ∞ ((realClockHomeomorph m).symm : ℝ → ℝ) := by
  apply Homeomorph.contDiff_symm (f₀' := speedClockDerivativeEquiv (density m) (density_pos m))
  · intro t
    exact speedClock_hasFDerivAt_equiv _ (density_smooth m).continuous (density_pos m) 0 t
  · exact clock_smooth m

/-- The actual real C∞ inverse is obtained from the computed positive derivative. -/
def realClockDiffeomorph (m : ℕ) : ℝ ≃ₘ[ℝ] ℝ where
  toEquiv := (realClockHomeomorph m).toEquiv
  contMDiff_toFun := (clock_smooth m).contMDiff
  contMDiff_invFun := (realClockHomeomorph_symm_smooth m).contMDiff

@[simp] theorem realClockDiffeomorph_apply (m : ℕ) (t : ℝ) :
    realClockDiffeomorph m t=clock m t := rfl

theorem realClockDiffeomorph_symm_hasDerivAt (m : ℕ) (s : ℝ) :
    HasDerivAt ((realClockDiffeomorph m).symm : ℝ → ℝ)
      (density m ((realClockDiffeomorph m).symm s))⁻¹ s := by
  let C := realClockDiffeomorph m
  exact (clock_hasDerivAt m (C.symm s)).of_local_left_inverse
    C.symm.continuous.continuousAt (density_pos m (C.symm s)).ne'
    (Eventually.of_forall fun y => by simpa only [C,realClockDiffeomorph_apply] using C.apply_symm_apply y)

theorem inverseClock_add_period (m : ℕ) (s : ℝ) :
    (realClockDiffeomorph m).symm (s+28)=(realClockDiffeomorph m).symm s+period m := by
  apply (clock_strictMono m).injective
  have hinv : ∀ t : ℝ,clock m ((realClockDiffeomorph m).symm t)=t := fun t => by
    simpa only [realClockDiffeomorph_apply] using (realClockDiffeomorph m).apply_symm_apply t
  rw [clock_add_period,hinv,hinv]

/-- Quotient descent to the actual Circle, for Circle-valued periodic maps. -/
def descendCircle {S : ℝ} {Γ : ℝ → Circle} (hS : 0<S) (hΓ : Function.Periodic Γ S) :
    Circle → Circle := hΓ.lift ∘ (AddCircle.homeomorphCircle hS.ne').symm

theorem descendCircle_scaled_exp {S : ℝ} {Γ : ℝ → Circle}
    (hS : 0<S) (hΓ : Function.Periodic Γ S) (t : ℝ) :
    descendCircle hS hΓ (Circle.exp (2*Real.pi/S*t))=Γ t := by
  have he : AddCircle.homeomorphCircle hS.ne' (t : AddCircle S)=
      Circle.exp (2*Real.pi/S*t) := by
    rw [AddCircle.homeomorphCircle_apply,AddCircle.toCircle_apply_mk]
  rw [← he]
  simp [descendCircle]

theorem descendCircle_rotated_arg {S : ℝ} {Γ : ℝ → Circle}
    (hS : 0<S) (hΓ : Function.Periodic Γ S) (t : ℝ) (z : Circle) :
    descendCircle hS hΓ z=Γ (t+S/(2*Real.pi)*
      Complex.arg ((Circle.exp (2*Real.pi/S*t))⁻¹*z : Circle)) := by
  rw [← descendCircle_scaled_exp hS hΓ]
  congr 1
  rw [mul_add,Circle.exp_add]
  have hs : 2*Real.pi/S*(S/(2*Real.pi)*
      Complex.arg ((Circle.exp (2*Real.pi/S*t))⁻¹*z : Circle))=
      Complex.arg ((Circle.exp (2*Real.pi/S*t))⁻¹*z : Circle) := by field_simp
  rw [hs,Circle.exp_arg]
  simp

/-- Actual local logarithm charts prove native smoothness of the quotient descent. -/
theorem descendCircle_contMDiff {S : ℝ} {Γ : ℝ → Circle}
    (hS : 0<S) (hΓ : Function.Periodic Γ S)
    (hsmooth : ContMDiff 𝓘(ℝ,ℝ) (𝓡 1) ∞ Γ) :
    ContMDiff (𝓡 1) (𝓡 1) ∞ (descendCircle hS hΓ) := by
  intro p
  obtain ⟨θ,rfl⟩ := Circle.exp_surjective p
  let t : ℝ := S/(2*Real.pi)*θ
  have ht : Circle.exp (2*Real.pi/S*t)=Circle.exp θ := by
    congr 1
    dsimp [t]
    field_simp
  let q : Circle → Circle := fun z => (Circle.exp θ)⁻¹*z
  have hq : ContMDiff (𝓡 1) (𝓡 1) ∞ q := contMDiff_const.mul contMDiff_id
  have hqc : ContMDiff (𝓡 1) 𝓘(ℝ,ℂ) ∞ (fun z => (q z : ℂ)) :=
    (contMDiff_coe_sphere (E := ℂ) (n := 1)).comp hq
  have hlog : ContDiffAt ℝ ∞ Complex.log (q (Circle.exp θ) : ℂ) := by
    have hh := (Complex.contDiffAt_log (n := ∞) Complex.one_mem_slitPlane).restrict_scalars ℝ
    simpa [q] using hh
  have harg : ContMDiffAt (𝓡 1) 𝓘(ℝ,ℝ) ∞
      (fun z => Complex.arg (q z : ℂ)) (Circle.exp θ) := by
    have hh := Complex.imCLM.contDiff.contMDiff.contMDiffAt.comp (Circle.exp θ)
      (hlog.contMDiffAt.comp (Circle.exp θ) hqc.contMDiffAt)
    simpa only [Function.comp_def,Complex.imCLM_apply,Complex.log_im] using hh
  have hcoord : ContMDiffAt (𝓡 1) 𝓘(ℝ,ℝ) ∞
      (fun z => t+S/(2*Real.pi)*Complex.arg (q z : ℂ)) (Circle.exp θ) := by
    have haff : ContDiff ℝ ∞ (fun x : ℝ => t+S/(2*Real.pi)*x) := by fun_prop
    exact haff.contMDiff.contMDiffAt.comp _ harg
  have hcomp := hsmooth.contMDiffAt.comp (Circle.exp θ) hcoord
  apply hcomp.congr_of_eventuallyEq
  filter_upwards [] with z
  exact (descendCircle_rotated_arg hS hΓ t z).trans (by rw [ht]; rfl)

/-- Actual real clock followed by the actual target scaled exponential. -/
def clockCircleCurve (m : ℕ) (t : ℝ) : Circle := Circle.exp (2*Real.pi/28*clock m t)

theorem clockCircleCurve_periodic (m : ℕ) :
    Function.Periodic (clockCircleCurve m) (period m) := by
  intro t
  unfold clockCircleCurve
  rw [clock_add_period]
  rw [show 2*Real.pi/28*(clock m t+28)=2*Real.pi/28*clock m t+2*Real.pi by ring]
  exact Circle.exp_add_two_pi _

theorem clockCircleCurve_smooth (m : ℕ) :
    ContMDiff 𝓘(ℝ,ℝ) (𝓡 1) ∞ (clockCircleCurve m) :=
  (PeriodicCircleCurve.scaled_exp_contMDiff 28).comp (clock_smooth m).contMDiff

def inverseClockCircleCurve (m : ℕ) (s : ℝ) : Circle :=
  Circle.exp (2*Real.pi/period m*(realClockDiffeomorph m).symm s)

theorem inverseClockCircleCurve_periodic (m : ℕ) :
    Function.Periodic (inverseClockCircleCurve m) 28 := by
  intro s
  unfold inverseClockCircleCurve
  rw [inverseClock_add_period]
  rw [mul_add,div_mul_cancel₀ _ (period_pos m).ne',Circle.exp_add_two_pi]

theorem inverseClockCircleCurve_smooth (m : ℕ) :
    ContMDiff 𝓘(ℝ,ℝ) (𝓡 1) ∞ (inverseClockCircleCurve m) :=
  (PeriodicCircleCurve.scaled_exp_contMDiff (period m)).comp
    (realClockDiffeomorph m).symm.contMDiff

/-- The genuine native Circle diffeomorphism of the two actual source clocks. -/
def sourceDiffeomorph (m : ℕ) : Circle ≃ₘ⟮𝓡 1,𝓡 1⟯ Circle where
  toFun := descendCircle (period_pos m) (clockCircleCurve_periodic m)
  invFun := descendCircle (by norm_num : (0 : ℝ)<28) (inverseClockCircleCurve_periodic m)
  left_inv p := by
    obtain ⟨t,rfl⟩ := PeriodicCircleCurve.scaled_exp_surjective (period_pos m) p
    rw [descendCircle_scaled_exp]
    change descendCircle _ _ (Circle.exp (2*Real.pi/28*clock m t))=_
    rw [descendCircle_scaled_exp]
    unfold inverseClockCircleCurve
    rw [← realClockDiffeomorph_apply,Diffeomorph.symm_apply_apply]
  right_inv p := by
    obtain ⟨s,rfl⟩ := PeriodicCircleCurve.scaled_exp_surjective (by norm_num : (0 : ℝ)<28) p
    rw [descendCircle_scaled_exp]
    change descendCircle _ _ (Circle.exp (2*Real.pi/period m*(realClockDiffeomorph m).symm s))=_
    rw [descendCircle_scaled_exp]
    unfold clockCircleCurve
    rw [← realClockDiffeomorph_apply,Diffeomorph.apply_symm_apply]
  contMDiff_toFun := descendCircle_contMDiff (period_pos m) (clockCircleCurve_periodic m) (clockCircleCurve_smooth m)
  contMDiff_invFun := descendCircle_contMDiff (by norm_num) (inverseClockCircleCurve_periodic m) (inverseClockCircleCurve_smooth m)

/-- The all-real scaled-exponential formula, not merely a finite crossing identity. -/
theorem sourceDiffeomorph_scaled_exp (m : ℕ) (t : ℝ) :
    sourceDiffeomorph m (Circle.exp (2*Real.pi/period m*t))=
      Circle.exp (2*Real.pi/28*clock m t) :=
  descendCircle_scaled_exp (period_pos m) (clockCircleCurve_periodic m) t

theorem sourceDiffeomorph_symm_scaled_exp (m : ℕ) (s : ℝ) :
    (sourceDiffeomorph m).symm (Circle.exp (2*Real.pi/28*s))=
      Circle.exp (2*Real.pi/period m*(realClockDiffeomorph m).symm s) :=
  descendCircle_scaled_exp (by norm_num) (inverseClockCircleCurve_periodic m) s

/-- An actual increasing degree-one angular lift. -/
def angleClock (m : ℕ) (θ : ℝ) : ℝ :=
  2*Real.pi/28*clock m (period m/(2*Real.pi)*θ)

theorem angleClock_hasDerivAt (m : ℕ) (θ : ℝ) :
    HasDerivAt (angleClock m)
      (period m/28*density m (period m/(2*Real.pi)*θ)) θ := by
  have hh := ((clock_hasDerivAt m (period m/(2*Real.pi)*θ)).comp θ
    ((hasDerivAt_id θ).const_mul (period m/(2*Real.pi)))).const_mul (2*Real.pi/28)
  have he : (2*Real.pi/28)*(density m (period m/(2*Real.pi)*θ)*(period m/(2*Real.pi)))=
      period m/28*density m (period m/(2*Real.pi)*θ) := by
    field_simp
  convert! hh using 1
  all_goals first | rfl | simpa only [mul_one] using he.symm

theorem angleClock_deriv_pos (m : ℕ) (θ : ℝ) : 0 < deriv (angleClock m) θ := by
  rw [(angleClock_hasDerivAt m θ).deriv]
  exact mul_pos (div_pos (period_pos m) (by norm_num)) (density_pos m _)

theorem angleClock_add_two_pi (m : ℕ) (θ : ℝ) :
    angleClock m (θ+2*Real.pi)=angleClock m θ+2*Real.pi := by
  unfold angleClock
  rw [show period m/(2*Real.pi)*(θ+2*Real.pi)=period m/(2*Real.pi)*θ+period m by field_simp]
  rw [clock_add_period]
  ring

theorem sourceDiffeomorph_exp (m : ℕ) (θ : ℝ) :
    sourceDiffeomorph m (Circle.exp θ)=Circle.exp (angleClock m θ) := by
  have hh := sourceDiffeomorph_scaled_exp m (period m/(2*Real.pi)*θ)
  have hθ : 2*Real.pi/period m*(period m/(2*Real.pi)*θ)=θ := by field_simp [width_nonzero m,(period_pos m).ne']
  simpa only [hθ,angleClock] using hh

/-- Every literal whole closed box, including its endpoints and inner collars. -/
theorem sourceDiffeomorph_oldBoxClock (m : ℕ) (p i : Fin 2) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) :
    sourceDiffeomorph m (Circle.exp (2*Real.pi/period m*oldBoxClock m p i s))=
      Circle.exp (2*Real.pi/28*newBoxClock p i s) := by
  rw [sourceDiffeomorph_scaled_exp,clock_oldBoxClock m p i hs]

/-- Actual K-box caller, throughout the full verified closed interval. -/
theorem leftAffine_oldCircle_sourceDiffeomorph (m : ℕ) (i : Fin 2) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) :
    leftAffine m (DoubleTwistCurve.circleCurve m
      (Circle.exp (2*Real.pi/period m*oldBoxClock m 0 i s)))=
      TwoBoxClosedCurve.circleCurve (IntegerTwistTangle.decreasingWord m) (IntegerTwistTangle.decreasingWord m)
        (sourceDiffeomorph m (Circle.exp (2*Real.pi/period m*oldBoxClock m 0 i s))) := by
  rw [sourceDiffeomorph_oldBoxClock m 0 i hs]
  exact leftAffine_oldCircle_box m i hs

/-- Actual L-box caller, with the pure positive quarter-turn and full source reversal. -/
theorem rightAffine_oldCircle_sourceDiffeomorph (m : ℕ) (i : Fin 2) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) :
    rightAffine m (DoubleTwistCurve.circleCurve m
      (Circle.exp (2*Real.pi/period m*oldBoxClock m 1 i s)))=
      TwoBoxClosedCurve.circleCurve (IntegerTwistTangle.decreasingWord m) (IntegerTwistTangle.decreasingWord m)
        (sourceDiffeomorph m (Circle.exp (2*Real.pi/period m*oldBoxClock m 1 i s))) := by
  rw [sourceDiffeomorph_oldBoxClock m 1 i hs]
  exact rightAffine_oldCircle_box m i hs

end KnotHolonomy.Family.TwoBoxSourceClock
