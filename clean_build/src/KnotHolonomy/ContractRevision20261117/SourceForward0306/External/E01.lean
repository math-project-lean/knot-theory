import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic

/-! Actual fixed 042 rounding constructor. SOURCE_READY, not yet checked.
The kernel is constructed, not assumed; Elaboration, kernel and actual-consumer completion flags remain separate. -/
noncomputable section
open MeasureTheory Set
open scoped Topology ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.External.E01

def rho : ℝ := 1 / 100
def epsilon : ℝ := rho / 2
def sourceClock (q : ℝ) : ℝ := 100 * q + 1 / 2
def oddTransition (q : ℝ) : ℝ :=
  Real.smoothTransition (sourceClock q) -
    Real.smoothTransition (1 - sourceClock q)
def kernel (q : ℝ) : ℝ := deriv oddTransition q / 2

theorem epsilon_pos : 0 < epsilon := by norm_num [epsilon, rho]
theorem epsilon_lt_rho : epsilon < rho := by norm_num [epsilon, rho]
theorem sourceClock_original (q : ℝ) :
    sourceClock q = (q + epsilon) / (2 * epsilon) := by
  dsimp [sourceClock, epsilon, rho]
  ring

theorem sourceClock_neg (q : ℝ) : sourceClock (-q) = 1 - sourceClock q := by
  dsimp [sourceClock]
  ring

theorem oddTransition_neg (q : ℝ) : oddTransition (-q) = -oddTransition q := by
  simp only [oddTransition, sourceClock_neg, sub_sub_cancel]
  ring

theorem oddTransition_smooth : ContDiff ℝ ∞ oddTransition := by
  unfold oddTransition sourceClock
  exact (Real.smoothTransition.contDiff.comp
    ((contDiff_const.mul contDiff_id).add contDiff_const)).sub
    (Real.smoothTransition.contDiff.comp
      (contDiff_const.sub ((contDiff_const.mul contDiff_id).add contDiff_const)))

theorem oddTransition_left (q : ℝ) (hq : q ≤ -epsilon) :
    oddTransition q = -1 := by
  have h0 : sourceClock q ≤ 0 := by
    dsimp [sourceClock, epsilon, rho] at *
    linarith
  have h1 : 1 ≤ 1 - sourceClock q := by linarith
  rw [oddTransition, Real.smoothTransition.zero_of_nonpos h0,
    Real.smoothTransition.one_of_one_le h1]
  norm_num

theorem oddTransition_right (q : ℝ) (hq : epsilon ≤ q) :
    oddTransition q = 1 := by
  have h1 : 1 ≤ sourceClock q := by
    dsimp [sourceClock, epsilon, rho] at *
    linarith
  have h0 : 1 - sourceClock q ≤ 0 := by linarith
  rw [oddTransition, Real.smoothTransition.one_of_one_le h1,
    Real.smoothTransition.zero_of_nonpos h0]
  norm_num

def cumulativeMass (q : ℝ) : ℝ := ∫ v in (-epsilon)..q, kernel v
def cumulativeMoment (q : ℝ) : ℝ := ∫ v in (-epsilon)..q, v * kernel v
def roundedAbs (q : ℝ) : ℝ :=
  q * (2 * cumulativeMass q - 1) - 2 * cumulativeMoment q
def incoming (q : ℝ) : ℝ := (q - roundedAbs q) / 2
def outgoing (q : ℝ) : ℝ := (q + roundedAbs q) / 2

theorem incoming_add_outgoing (q : ℝ) : incoming q + outgoing q = q := by
  dsimp [incoming, outgoing]
  ring

theorem incoming_formula (q : ℝ) :
    incoming q = q * (1 - cumulativeMass q) + cumulativeMoment q := by
  dsimp [incoming, roundedAbs]
  ring

theorem outgoing_formula (q : ℝ) :
    outgoing q = q * cumulativeMass q - cumulativeMoment q := by
  dsimp [outgoing, roundedAbs]
  ring


theorem oddTransition_monotone : Monotone oddTransition := by
  intro x y hxy
  have hc : sourceClock x ≤ sourceClock y := by
    dsimp [sourceClock]
    linarith
  exact sub_le_sub (Real.smoothTransition.monotone hc)
    (Real.smoothTransition.monotone (sub_le_sub_left hc 1))

theorem kernel_smooth : ContDiff ℝ ∞ kernel := by
  exact ((contDiff_infty_iff_deriv.mp oddTransition_smooth).2).div_const 2

theorem kernel_nonneg (q : ℝ) : 0 ≤ kernel q := by
  exact div_nonneg (oddTransition_monotone.deriv_nonneg) (by norm_num)

theorem kernel_zero_left (q : ℝ) (hq : q < -epsilon) : kernel q = 0 := by
  have he : oddTransition =ᶠ[𝓝 q] fun _ => (-1 : ℝ) := by
    filter_upwards [Iio_mem_nhds hq] with x hx
    exact oddTransition_left x hx.le
  simp only [kernel, he.deriv_eq, deriv_const, zero_div]

theorem kernel_zero_right (q : ℝ) (hq : epsilon < q) : kernel q = 0 := by
  have he : oddTransition =ᶠ[𝓝 q] fun _ => (1 : ℝ) := by
    filter_upwards [Ioi_mem_nhds hq] with x hx
    exact oddTransition_right x hx.le
  simp only [kernel, he.deriv_eq, deriv_const, zero_div]

theorem kernel_support_subset : Function.support kernel ⊆ Icc (-epsilon) epsilon := by
  intro q hq
  constructor
  · by_contra h
    exact hq (kernel_zero_left q (lt_of_not_ge h))
  · by_contra h
    exact hq (kernel_zero_right q (lt_of_not_ge h))

theorem kernel_even (q : ℝ) : kernel (-q) = kernel q := by
  have hd (x : ℝ) : HasDerivAt oddTransition (deriv oddTransition x) x :=
    ((contDiff_infty_iff_deriv.mp oddTransition_smooth).1 x).hasDerivAt
  have he : (fun x => oddTransition (-x)) = fun x => -oddTransition x :=
    funext oddTransition_neg
  have hl := (hd (-q)).comp q (hasDerivAt_id q).neg
  have hr := (hd q).neg
  change HasDerivAt (fun x => oddTransition (-x)) (deriv oddTransition (-q) * (-1)) q at hl
  rw [he] at hl
  have hh := hl.unique hr
  dsimp [kernel]
  try dsimp at hh
  linarith

theorem momentIntegrand_odd (q : ℝ) : (-q) * kernel (-q) = -(q * kernel q) := by
  rw [kernel_even]
  ring

theorem primitive_smooth_deriv (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) (a : ℝ) :
    ContDiff ℝ ∞ (fun q => ∫ v in a..q, f v) ∧
      ∀ q, HasDerivAt (fun q => ∫ v in a..q, f v) (f q) q := by
  have hd (q : ℝ) : HasDerivAt (fun q => ∫ v in a..q, f v) (f q) q :=
    (hf.continuous.integral_hasStrictDerivAt a q).hasDerivAt
  refine ⟨contDiff_infty_iff_deriv.mpr ⟨fun q => (hd q).differentiableAt, ?_⟩, hd⟩
  convert hf using 1
  funext q
  exact (hd q).deriv

theorem cumulativeMass_smooth : ContDiff ℝ ∞ cumulativeMass :=
  (primitive_smooth_deriv kernel kernel_smooth (-epsilon)).1

theorem cumulativeMass_hasDerivAt (q : ℝ) :
    HasDerivAt cumulativeMass (kernel q) q :=
  (primitive_smooth_deriv kernel kernel_smooth (-epsilon)).2 q

theorem cumulativeMoment_smooth : ContDiff ℝ ∞ cumulativeMoment :=
  (primitive_smooth_deriv (fun v => v * kernel v)
    (contDiff_id.mul kernel_smooth) (-epsilon)).1

theorem cumulativeMoment_hasDerivAt (q : ℝ) :
    HasDerivAt cumulativeMoment (q * kernel q) q :=
  (primitive_smooth_deriv (fun v => v * kernel v)
    (contDiff_id.mul kernel_smooth) (-epsilon)).2 q

theorem cumulativeMass_formula (q : ℝ) :
    cumulativeMass q = (oddTransition q + 1) / 2 := by
  have hd (x : ℝ) : HasDerivAt (fun x => oddTransition x / 2) (kernel x) x := by
    exact ((contDiff_infty_iff_deriv.mp oddTransition_smooth).1 x).hasDerivAt.div_const 2
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ => hd x) (kernel_smooth.continuous.intervalIntegrable (-epsilon) q)
  change cumulativeMass q = _ at h
  rw [oddTransition_left (-epsilon) le_rfl] at h
  convert h using 1 <;> ring

theorem cumulativeMass_bounds (q : ℝ) : 0 ≤ cumulativeMass q ∧ cumulativeMass q ≤ 1 := by
  rw [cumulativeMass_formula]
  have h0 := Real.smoothTransition.nonneg (sourceClock q)
  have h1 := Real.smoothTransition.le_one (sourceClock q)
  have h2 := Real.smoothTransition.nonneg (1 - sourceClock q)
  have h3 := Real.smoothTransition.le_one (1 - sourceClock q)
  dsimp [oddTransition]
  constructor <;> linarith

theorem kernel_interval_mass : (∫ v in (-epsilon)..epsilon, kernel v) = 1 := by
  change cumulativeMass epsilon = 1
  rw [cumulativeMass_formula, oddTransition_right epsilon le_rfl]
  norm_num

theorem roundedAbs_smooth : ContDiff ℝ ∞ roundedAbs := by
  exact (contDiff_id.mul ((contDiff_const.mul cumulativeMass_smooth).sub contDiff_const)).sub
    (contDiff_const.mul cumulativeMoment_smooth)

theorem roundedAbs_hasDerivAt (q : ℝ) :
    HasDerivAt roundedAbs (2 * cumulativeMass q - 1) q := by
  have hd : HasDerivAt roundedAbs
      (1 * (2 * cumulativeMass q - 1) + q * (2 * kernel q) - 2 * (q * kernel q)) q :=
    ((hasDerivAt_id q).mul
      (((cumulativeMass_hasDerivAt q).const_mul 2).sub_const 1)).sub
        ((cumulativeMoment_hasDerivAt q).const_mul 2)
  convert hd using 1 <;> ring

theorem incoming_hasDerivAt (q : ℝ) :
    HasDerivAt incoming (1 - cumulativeMass q) q := by
  have hd : HasDerivAt incoming ((1 - (2 * cumulativeMass q - 1)) / 2) q :=
    ((hasDerivAt_id q).sub (roundedAbs_hasDerivAt q)).div_const 2
  convert hd using 1 <;> ring

theorem outgoing_hasDerivAt (q : ℝ) :
    HasDerivAt outgoing (cumulativeMass q) q := by
  have hd : HasDerivAt outgoing ((1 + (2 * cumulativeMass q - 1)) / 2) q :=
    ((hasDerivAt_id q).add (roundedAbs_hasDerivAt q)).div_const 2
  convert hd using 1 <;> ring

theorem incoming_deriv_nonneg (q : ℝ) : 0 ≤ deriv incoming q := by
  rw [(incoming_hasDerivAt q).deriv]
  exact sub_nonneg.mpr (cumulativeMass_bounds q).2

theorem outgoing_deriv_nonneg (q : ℝ) : 0 ≤ deriv outgoing q := by
  rw [(outgoing_hasDerivAt q).deriv]
  exact (cumulativeMass_bounds q).1

theorem corner_deriv_sum (q : ℝ) : deriv incoming q + deriv outgoing q = 1 := by
  rw [(incoming_hasDerivAt q).deriv, (outgoing_hasDerivAt q).deriv]
  ring

theorem kernel_interval_moment : (∫ v in (-epsilon)..epsilon, v * kernel v) = 0 := by
  have he : (fun v : ℝ => (-v) * kernel (-v)) = fun v => -(v * kernel v) :=
    funext momentIntegrand_odd
  have h := intervalIntegral.integral_comp_neg (fun v : ℝ => v * kernel v) (a := -epsilon) (b := epsilon)
  rw [he, intervalIntegral.integral_neg] at h
  simp only [neg_neg] at h
  linarith

theorem cumulativeMass_left (q : ℝ) (hq : q ≤ -epsilon) : cumulativeMass q = 0 := by
  rw [cumulativeMass_formula, oddTransition_left q hq]
  norm_num

theorem cumulativeMass_right (q : ℝ) (hq : epsilon ≤ q) : cumulativeMass q = 1 := by
  rw [cumulativeMass_formula, oddTransition_right q hq]
  norm_num

theorem cumulativeMoment_left (q : ℝ) (hq : q ≤ -epsilon) : cumulativeMoment q = 0 := by
  change (∫ v in (-epsilon)..q, v * kernel v) = 0
  have he : (∫ v in (-epsilon)..q, v * kernel v) =
      ∫ v in (-epsilon)..q, (0 : ℝ) := by
    apply intervalIntegral.integral_congr_uIoo
    intro v hv
    rw [uIoo_of_ge hq] at hv
    change v * kernel v = 0
    rw [kernel_zero_left v hv.2, mul_zero]
  simpa using he

theorem cumulativeMoment_right (q : ℝ) (hq : epsilon ≤ q) : cumulativeMoment q = 0 := by
  have hc : Continuous (fun v : ℝ => v * kernel v) :=
    continuous_id.mul kernel_smooth.continuous
  have hz : (∫ v in epsilon..q, v * kernel v) = 0 := by
    have he : (∫ v in epsilon..q, v * kernel v) = ∫ v in epsilon..q, (0 : ℝ) := by
      apply intervalIntegral.integral_congr_uIoo
      intro v hv
      rw [uIoo_of_le hq] at hv
      change v * kernel v = 0
      rw [kernel_zero_right v hv.1, mul_zero]
    simpa using he
  have ha := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hc.intervalIntegrable (-epsilon) epsilon) (hc.intervalIntegrable epsilon q)
  change _ = cumulativeMoment q at ha
  rw [kernel_interval_moment, hz] at ha
  linarith

theorem incoming_left (q : ℝ) (hq : q ≤ -epsilon) : incoming q = q := by
  rw [incoming_formula, cumulativeMass_left q hq, cumulativeMoment_left q hq]
  ring

theorem outgoing_left (q : ℝ) (hq : q ≤ -epsilon) : outgoing q = 0 := by
  rw [outgoing_formula, cumulativeMass_left q hq, cumulativeMoment_left q hq]
  ring

theorem incoming_right (q : ℝ) (hq : epsilon ≤ q) : incoming q = 0 := by
  rw [incoming_formula, cumulativeMass_right q hq, cumulativeMoment_right q hq]
  ring

theorem outgoing_right (q : ℝ) (hq : epsilon ≤ q) : outgoing q = q := by
  rw [outgoing_formula, cumulativeMass_right q hq, cumulativeMoment_right q hq]
  ring

theorem incoming_monotone : Monotone incoming :=
  monotone_of_deriv_nonneg (fun q => (incoming_hasDerivAt q).differentiableAt)
    incoming_deriv_nonneg

theorem outgoing_monotone : Monotone outgoing :=
  monotone_of_deriv_nonneg (fun q => (outgoing_hasDerivAt q).differentiableAt)
    outgoing_deriv_nonneg

theorem incoming_nonpos (q : ℝ) : incoming q ≤ 0 := by
  by_cases hq : q ≤ epsilon
  · simpa [incoming_right epsilon le_rfl] using incoming_monotone hq
  · rw [incoming_right q (le_of_not_ge hq)]

theorem outgoing_nonneg (q : ℝ) : 0 ≤ outgoing q := by
  by_cases hq : -epsilon ≤ q
  · simpa [outgoing_left (-epsilon) le_rfl] using outgoing_monotone hq
  · rw [outgoing_left q (le_of_not_ge hq)]

theorem corner_square_bounds (q : ℝ) (hq : q ∈ Icc (-rho) rho) :
    -rho ≤ incoming q ∧ incoming q ≤ 0 ∧ 0 ≤ outgoing q ∧ outgoing q ≤ rho := by
  have hl : -rho ≤ -epsilon := neg_le_neg epsilon_lt_rho.le
  have hr : epsilon ≤ rho := epsilon_lt_rho.le
  refine ⟨?_, incoming_nonpos q, outgoing_nonneg q, ?_⟩
  · simpa [incoming_left (-rho) hl] using incoming_monotone hq.1
  · simpa [outgoing_right rho hr] using outgoing_monotone hq.2

theorem roundedAbs_ge_abs (q : ℝ) : |q| ≤ roundedAbs q := by
  have ha := incoming_nonpos q
  have hb := outgoing_nonneg q
  dsimp [incoming, outgoing] at ha hb
  rw [abs_le]
  constructor <;> linarith

theorem incoming_left_germ : incoming =ᶠ[𝓝 (-rho)] fun q => q := by
  filter_upwards [Iio_mem_nhds (neg_lt_neg epsilon_lt_rho)] with q hq
  exact incoming_left q hq.le

theorem outgoing_left_germ : outgoing =ᶠ[𝓝 (-rho)] fun _ => (0 : ℝ) := by
  filter_upwards [Iio_mem_nhds (neg_lt_neg epsilon_lt_rho)] with q hq
  exact outgoing_left q hq.le

theorem incoming_right_germ : incoming =ᶠ[𝓝 rho] fun _ => (0 : ℝ) := by
  filter_upwards [Ioi_mem_nhds epsilon_lt_rho] with q hq
  exact incoming_right q hq.le

theorem outgoing_right_germ : outgoing =ᶠ[𝓝 rho] fun q => q := by
  filter_upwards [Ioi_mem_nhds epsilon_lt_rho] with q hq
  exact outgoing_right q hq.le

theorem incoming_smooth : ContDiff ℝ ∞ incoming :=
  (contDiff_id.sub roundedAbs_smooth).div_const 2

theorem outgoing_smooth : ContDiff ℝ ∞ outgoing :=
  (contDiff_id.add roundedAbs_smooth).div_const 2

theorem kernel_hasCompactSupport : HasCompactSupport kernel := by
  apply HasCompactSupport.intro isCompact_Icc
  intro q hq
  by_cases hl : q < -epsilon
  · exact kernel_zero_left q hl
  · exact kernel_zero_right q (lt_of_not_ge (fun hr => hq ⟨le_of_not_gt hl, hr⟩))

theorem kernel_support_inside : Function.support kernel ⊆ Ioc (-rho) rho := by
  intro q hq
  obtain ⟨hl, hr⟩ := kernel_support_subset hq
  exact ⟨(neg_lt_neg epsilon_lt_rho).trans_le hl, hr.trans epsilon_lt_rho.le⟩

theorem kernel_total_mass : (∫ q : ℝ, kernel q) = 1 := by
  have hd (x : ℝ) : HasDerivAt (fun x => oddTransition x / 2) (kernel x) x := by
    exact ((contDiff_infty_iff_deriv.mp oddTransition_smooth).1 x).hasDerivAt.div_const 2
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ => hd x) (kernel_smooth.continuous.intervalIntegrable (-rho) rho)
  rw [intervalIntegral.integral_eq_integral_of_support_subset kernel_support_inside] at h
  rw [oddTransition_right rho epsilon_lt_rho.le,
    oddTransition_left (-rho) (neg_le_neg epsilon_lt_rho.le)] at h
  norm_num at h ⊢
  exact h

theorem kernel_total_moment : (∫ q : ℝ, q * kernel q) = 0 := by
  have hs : Function.support (fun q : ℝ => q * kernel q) ⊆ Ioc (-rho) rho := by
    intro q hq
    apply kernel_support_inside
    intro hz
    exact hq (by change q * kernel q = 0; rw [hz, mul_zero])
  have he : (fun v : ℝ => (-v) * kernel (-v)) = fun v => -(v * kernel v) :=
    funext momentIntegrand_odd
  have h := intervalIntegral.integral_comp_neg (fun v : ℝ => v * kernel v) (a := -rho) (b := rho)
  rw [he, intervalIntegral.integral_neg] at h
  simp only [neg_neg] at h
  rw [intervalIntegral.integral_eq_integral_of_support_subset hs] at h
  linarith

theorem cumulativeMass_rho_spec (q : ℝ) :
    cumulativeMass q = ∫ v in (-rho)..q, kernel v := by
  have hc := kernel_smooth.continuous
  have ha := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hc.intervalIntegrable (-epsilon) (-rho)) (hc.intervalIntegrable (-rho) q)
  change cumulativeMass (-rho) + _ = cumulativeMass q at ha
  rw [cumulativeMass_left (-rho) (neg_le_neg epsilon_lt_rho.le), zero_add] at ha
  exact ha.symm

theorem cumulativeMoment_rho_spec (q : ℝ) :
    cumulativeMoment q = ∫ v in (-rho)..q, v * kernel v := by
  have hc : Continuous (fun v : ℝ => v * kernel v) :=
    continuous_id.mul kernel_smooth.continuous
  have ha := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hc.intervalIntegrable (-epsilon) (-rho)) (hc.intervalIntegrable (-rho) q)
  change cumulativeMoment (-rho) + _ = cumulativeMoment q at ha
  rw [cumulativeMoment_left (-rho) (neg_le_neg epsilon_lt_rho.le), zero_add] at ha
  exact ha.symm

theorem kernel_tsupport_inside : tsupport kernel ⊆ Ioo (-rho) rho := by
  have hs : tsupport kernel ⊆ Icc (-epsilon) epsilon :=
    closure_minimal kernel_support_subset isClosed_Icc
  intro q hq
  obtain ⟨hl, hr⟩ := hs hq
  exact ⟨(neg_lt_neg epsilon_lt_rho).trans_le hl, hr.trans_lt epsilon_lt_rho⟩

end KnotHolonomy.ContractRevision20261117.SourceForward0306.External.E01

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306
open External.E01
structure E01Data where
  kappa : ℝ → ℝ
  C : ℝ → ℝ
  M0 : ℝ → ℝ
  R : ℝ → ℝ
  A : ℝ → ℝ
  B : ℝ → ℝ
  kappa_eq : kappa = kernel
  C_spec : ∀ q, C q = ∫ v in (-rho)..q, kappa v
  M_spec : ∀ q, M0 q = ∫ v in (-rho)..q, v * kappa v
  R_spec : ∀ q, R q = q * (2 * C q - 1) - 2 * M0 q
  A_spec : ∀ q, A q = (q - R q) / 2
  B_spec : ∀ q, B q = (q + R q) / 2
  smooth_kappa : ContDiff ℝ ∞ kappa
  compact_kappa : HasCompactSupport kappa
  support_inside : tsupport kappa ⊆ Set.Ioo (-rho) rho
  even_kappa : ∀ q, kappa (-q) = kappa q
  nonneg_kappa : ∀ q, 0 ≤ kappa q
  mass_one : (∫ q : ℝ, kappa q) = 1
  moment_zero : (∫ q : ℝ, q * kappa q) = 0
  smooth_C : ContDiff ℝ ∞ C
  smooth_M : ContDiff ℝ ∞ M0
  smooth_R : ContDiff ℝ ∞ R
  smooth_A : ContDiff ℝ ∞ A
  smooth_B : ContDiff ℝ ∞ B
  C_deriv : ∀ q, HasDerivAt C (kappa q) q
  M_deriv : ∀ q, HasDerivAt M0 (q * kappa q) q
  R_deriv : ∀ q, HasDerivAt R (2 * C q - 1) q
  A_deriv : ∀ q, HasDerivAt A (1 - C q) q
  B_deriv : ∀ q, HasDerivAt B (C q) q
  C_bounds : ∀ q, 0 ≤ C q ∧ C q ≤ 1
  sum_eq : ∀ q, A q + B q = q
  A_nonpos : ∀ q, A q ≤ 0
  B_nonneg : ∀ q, 0 ≤ B q
  A_deriv_nonneg : ∀ q, 0 ≤ deriv A q
  B_deriv_nonneg : ∀ q, 0 ≤ deriv B q
  deriv_sum : ∀ q, deriv A q + deriv B q = 1
  square_bounds : ∀ q ∈ Set.Icc (-rho) rho,
    -rho ≤ A q ∧ A q ≤ 0 ∧ 0 ≤ B q ∧ B q ≤ rho
  A_left : ∀ q, q ≤ -epsilon → A q = q
  B_left : ∀ q, q ≤ -epsilon → B q = 0
  A_right : ∀ q, epsilon ≤ q → A q = 0
  B_right : ∀ q, epsilon ≤ q → B q = q
  A_left_germ : A =ᶠ[𝓝 (-rho)] fun q => q
  B_left_germ : B =ᶠ[𝓝 (-rho)] fun _ => (0 : ℝ)
  A_right_germ : A =ᶠ[𝓝 rho] fun _ => (0 : ℝ)
  B_right_germ : B =ᶠ[𝓝 rho] fun q => q

def fixedRoundingData : E01Data where
  kappa := kernel
  C := cumulativeMass
  M0 := cumulativeMoment
  R := roundedAbs
  A := incoming
  B := outgoing
  kappa_eq := rfl
  C_spec := cumulativeMass_rho_spec
  M_spec := cumulativeMoment_rho_spec
  R_spec := fun _ => rfl
  A_spec := fun _ => rfl
  B_spec := fun _ => rfl
  smooth_kappa := kernel_smooth
  compact_kappa := kernel_hasCompactSupport
  support_inside := kernel_tsupport_inside
  even_kappa := kernel_even
  nonneg_kappa := kernel_nonneg
  mass_one := kernel_total_mass
  moment_zero := kernel_total_moment
  smooth_C := cumulativeMass_smooth
  smooth_M := cumulativeMoment_smooth
  smooth_R := roundedAbs_smooth
  smooth_A := incoming_smooth
  smooth_B := outgoing_smooth
  C_deriv := cumulativeMass_hasDerivAt
  M_deriv := cumulativeMoment_hasDerivAt
  R_deriv := roundedAbs_hasDerivAt
  A_deriv := incoming_hasDerivAt
  B_deriv := outgoing_hasDerivAt
  C_bounds := cumulativeMass_bounds
  sum_eq := incoming_add_outgoing
  A_nonpos := incoming_nonpos
  B_nonneg := outgoing_nonneg
  A_deriv_nonneg := incoming_deriv_nonneg
  B_deriv_nonneg := outgoing_deriv_nonneg
  deriv_sum := corner_deriv_sum
  square_bounds := corner_square_bounds
  A_left := incoming_left
  B_left := outgoing_left
  A_right := incoming_right
  B_right := outgoing_right
  A_left_germ := incoming_left_germ
  B_left_germ := outgoing_left_germ
  A_right_germ := incoming_right_germ
  B_right_germ := outgoing_right_germ
end KnotHolonomy.ContractRevision20261117.SourceForward0306

#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.fixedRoundingData
