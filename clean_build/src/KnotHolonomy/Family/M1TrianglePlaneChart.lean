import KnotHolonomy.Family.TwoBoxProjection
import KnotHolonomy.Family.TwoBoxConnectorSourceCharts
import KnotHolonomy.Geometry.RegularArcClock
import KnotHolonomy.Unknotting.DiagramEquivalence.ParametricLocalMotion
import KnotHolonomy.Unknotting.DiagramEquivalence.TripleNormalForms
import KnotHolonomy.Unknotting.DiagramEquivalence.TripleSourceArcs
import TauCeti.Analysis.Calculus.Hadamard
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Actual positive global normalization of the independent m1 RIII triangle

This file constructs the three actual source arcs, the positive global native
plane and its genuine inverse, whole BEFORE template matching, full Circle
foreign-source exclusion, actual compact motion/support and literal positive
ordered coordinate Jacobian. The public plane is compactMotion.final.
The proof uses actual scalar guards/flows/whole CLOSED piece geometry, not
finite Gauss data or desired geometry/inverse/ordering/embedding certificates.
Raw-vs-compact equality is proved only on coordinate K16; the BEFORE prefix
preserves that set and the modelDisk. SourceArc source=(-10,10), including
separate CLOSED ±10/joins/corners/wrap/cutpoint guards, is unchanged.
Current source/check/active-handle/audit status and exact hashes are recorded
in the owned HANDOFF. Mathematical construction alone is not an audit receipt.
RIII AFTER/afterNoOther/RI/finite FreeEquiv/named Conway calibration are separate
future gates; BEFORE normalization does not identify the AFTER template.
-/

noncomputable section
open Set Function Filter Topology MeasureTheory Polynomial
open scoped Manifold ContDiff BigOperators
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

namespace KnotHolonomy.Family.M1TrianglePlaneChart
open KnotHolonomy.Geometry
open KnotHolonomy.Unknotting KnotHolonomy.Unknotting.DiagramEquivalence
open KnotHolonomy.Unknotting.DiagramEquivalence.Reidemeister
open IntegerTwistTangle

private abbrev tau := Real.smoothTransition
private theorem tau_zero_of_nonpos {x : ℝ} (hx : x≤0) : tau x=0 :=
  Real.smoothTransition.zero_of_nonpos hx
private theorem tau_one_of_one_le {x : ℝ} (hx : 1≤x) : tau x=1 :=
  Real.smoothTransition.one_of_one_le hx

private theorem tau_reflect (x : ℝ) : tau (1-x)=1-tau x := by
  have hd := (Real.smoothTransition.pos_denom x).ne'
  change expNegInvGlue (1-x) /
    (expNegInvGlue (1-x)+expNegInvGlue (1-(1-x))) =
    1-expNegInvGlue x/(expNegInvGlue x+expNegInvGlue (1-x))
  rw [show 1-(1-x)=x by ring]
  rw [add_comm (expNegInvGlue (1-x)) (expNegInvGlue x)]
  field_simp
  ring

private theorem glue_hasDerivAt (x : ℝ) :
    HasDerivAt expNegInvGlue (x⁻¹^2*expNegInvGlue x) x := by
  simpa using expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul (1 : ℝ[X]) x

private def tauSlope (x : ℝ) : ℝ :=
  tau x*(1-tau x)*(x⁻¹^2+(1-x)⁻¹^2)

private theorem tau_hasDerivAt (x : ℝ) : HasDerivAt tau (tauSlope x) x := by
  have ha := glue_hasDerivAt x
  have hb := (glue_hasDerivAt (1-x)).comp x
    ((hasDerivAt_const x (1:ℝ)).sub (hasDerivAt_id x))
  have hd := ha.div (ha.add hb) (Real.smoothTransition.pos_denom x).ne'
  change HasDerivAt
    (fun y => expNegInvGlue y/(expNegInvGlue y+expNegInvGlue (1-y))) _ x
  convert hd using 1
  · rfl
  · unfold tauSlope tau Real.smoothTransition
    simp only [Pi.add_apply,Function.comp_apply]
    field_simp [(Real.smoothTransition.pos_denom x).ne']
    ring

private theorem tauSlope_nonneg (x : ℝ) : 0≤tauSlope x := by
  have h0:=Real.smoothTransition.nonneg x
  have h1:=Real.smoothTransition.le_one x
  unfold tauSlope
  positivity

private theorem tauSlope_reflect (x : ℝ) : tauSlope (1-x)=tauSlope x := by
  simp only [tauSlope,tau_reflect,show 1-(1-x)=x by ring]
  ring

private theorem tauSlope_zero_left {x : ℝ} (hx : x≤0) : tauSlope x=0 := by
  simp [tauSlope,tau,Real.smoothTransition.zero_of_nonpos hx]

private theorem tauSlope_zero_right {x : ℝ} (hx : 1≤x) : tauSlope x=0 := by
  simp [tauSlope,tau,Real.smoothTransition.one_of_one_le hx]

private theorem tauSlope_pos {x : ℝ} (hx : 0<x) (h1 : x<1) :
    0<tauSlope x := by
  have ht0:=Real.smoothTransition.pos_of_pos hx
  have ht1:=Real.smoothTransition.lt_one_of_lt_one h1
  have hi : 0<x⁻¹^2 := sq_pos_of_ne_zero (inv_ne_zero hx.ne')
  unfold tauSlope
  exact mul_pos (mul_pos ht0 (sub_pos.mpr ht1))
    (add_pos_of_pos_of_nonneg hi (sq_nonneg _))

private theorem reciprocal_square_mid {x : ℝ}
    (hx : 1/3≤x) (h1 : x≤2/3) :
    x⁻¹^2+(1-x)⁻¹^2≤45/4 := by
  have hx0 : 0<x := by linarith
  have hx1 : 0<1-x := by linarith
  let a := x*(1-x)
  have ha : 0<a := mul_pos hx0 hx1
  have hal : 2/9≤a := by
    have hh:=mul_nonneg (show 0≤x-1/3 by linarith)
      (show 0≤2/3-x by linarith)
    dsimp [a]
    nlinarith
  have hf : 0≤(a-2/9)*(a+2/5) := by positivity
  have he : x⁻¹^2+(1-x)⁻¹^2=(1-2*a)/a^2 := by
    dsimp [a]
    field_simp
    ring
  rw [he]
  apply (div_le_iff₀ (sq_pos_of_pos ha)).mpr
  nlinarith [hf]

private theorem tauSlope_le_four_mid {x : ℝ}
    (hx : 1/3≤x) (h1 : x≤2/3) : tauSlope x≤4 := by
  have ht0:=Real.smoothTransition.nonneg x
  have ht1:=Real.smoothTransition.le_one x
  have hprod : tau x*(1-tau x)≤1/4 := by
    nlinarith [sq_nonneg (tau x-1/2)]
  have hsum0 : 0≤x⁻¹^2+(1-x)⁻¹^2 := by positivity
  have hh:=mul_le_mul_of_nonneg_right hprod hsum0
  have hr:=reciprocal_square_mid hx h1
  unfold tauSlope
  nlinarith


private theorem polynomial_exp_bound {t : ℝ} (ht : 3≤t) :
    t^2+9/4 ≤ (45/4)*Real.exp (t-3) := by
  have hq := Real.quadratic_le_exp_of_nonneg (show 0≤t-3 by linarith)
  have hm := mul_le_mul_of_nonneg_left hq (by norm_num : (0:ℝ)≤45/4)
  nlinarith [sq_nonneg (t-3)]

private theorem exp_three_halves_gt_three : 3<Real.exp (3/2:ℝ) := by
  have h1 := Real.exp_one_gt_two
  have hh := Real.add_one_le_exp (1/2:ℝ)
  have he : Real.exp (3/2:ℝ)=Real.exp 1*Real.exp (1/2:ℝ) := by
    rw [←Real.exp_add]
    norm_num
  rw [he]
  nlinarith

private theorem tau_le_exp_outer {x : ℝ} (hx : 0<x) (h1 : x≤1/3) :
    tau x ≤ Real.exp (3/2-x⁻¹) := by
  have hy : 0<1-x := by linarith
  have ha := expNegInvGlue.nonneg x
  have hb := expNegInvGlue.pos_of_pos hy
  have hd : expNegInvGlue (1-x)≤expNegInvGlue x+expNegInvGlue (1-x) := by
    linarith
  have hfrac : tau x≤expNegInvGlue x/expNegInvGlue (1-x) :=
    div_le_div_of_nonneg_left ha hb hd
  have hyinv : (1-x)⁻¹≤3/2 := by
    have hh := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<2/3)
      (show (2/3:ℝ)≤1-x by linarith)
    norm_num [one_div] at hh
    exact hh
  have he : expNegInvGlue x/expNegInvGlue (1-x)=
      Real.exp ((1-x)⁻¹-x⁻¹) := by
    simp only [expNegInvGlue,not_le.mpr hx,not_le.mpr hy,ite_false]
    rw [←Real.exp_sub]
    congr 1
    ring
  exact hfrac.trans (he ▸ Real.exp_le_exp.mpr (by linarith))

private theorem tauSlope_le_four_outer {x : ℝ} (hx : 0<x) (h1 : x≤1/3) :
    tauSlope x≤4 := by
  have ht : 3≤x⁻¹ := by
    have hh := one_div_le_one_div_of_le hx h1
    norm_num [one_div] at hh
    exact hh
  have hyinv : (1-x)⁻¹≤3/2 := by
    have hh := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<2/3)
      (show (2/3:ℝ)≤1-x by linarith)
    norm_num [one_div] at hh
    exact hh
  have hyinv0 : 0≤(1-x)⁻¹ := inv_nonneg.mpr (by linarith)
  have hr : x⁻¹^2+(1-x)⁻¹^2≤x⁻¹^2+9/4 := by nlinarith
  have hτ : tau x*(1-tau x)≤tau x := by
    nlinarith [sq_nonneg (tau x)]
  have hsum : 0≤x⁻¹^2+(1-x)⁻¹^2 := by positivity
  have h0 := Real.smoothTransition.nonneg x
  have hmain : tauSlope x≤Real.exp (3/2-x⁻¹)*(x⁻¹^2+9/4) := by
    exact (mul_le_mul_of_nonneg_right hτ hsum).trans
      (mul_le_mul (tau_le_exp_outer hx h1) hr hsum (Real.exp_pos _).le)
  have hp := mul_le_mul_of_nonneg_left (polynomial_exp_bound ht)
    (Real.exp_pos (3/2-x⁻¹)).le
  have he : Real.exp (3/2-x⁻¹)*((45/4)*Real.exp (x⁻¹-3))=
      (45/4)/Real.exp (3/2:ℝ) := by
    rw [mul_comm (45/4) (Real.exp (x⁻¹-3)),←mul_assoc,←Real.exp_add]
    have ha : (3/2-x⁻¹)+(x⁻¹-3)=-(3/2:ℝ) := by ring
    rw [ha,Real.exp_neg]
    ring
  rw [he] at hp
  have hb : (45/4)/Real.exp (3/2:ℝ)≤4 := by
    apply (div_le_iff₀ (Real.exp_pos _)).mpr
    linarith [exp_three_halves_gt_three]
  exact hmain.trans (hp.trans hb)

private theorem tauSlope_le_four (x : ℝ) : tauSlope x≤4 := by
  by_cases h0 : x≤0
  · rw [tauSlope_zero_left h0]; norm_num
  by_cases h1 : 1≤x
  · rw [tauSlope_zero_right h1]; norm_num
  by_cases hthird : x≤1/3
  · exact tauSlope_le_four_outer (lt_of_not_ge h0) hthird
  by_cases htwo : x≤2/3
  · exact tauSlope_le_four_mid (le_of_not_ge hthird) htwo
  rw [←tauSlope_reflect]
  exact tauSlope_le_four_outer (by linarith) (by linarith)

private theorem tau_deriv (x : ℝ) : deriv tau x=tauSlope x :=
  (tau_hasDerivAt x).deriv

private theorem tau_deriv_bounds (x : ℝ) : 0≤deriv tau x ∧ deriv tau x≤4 := by
  rw [tau_deriv]
  exact ⟨tauSlope_nonneg x,tauSlope_le_four x⟩

private def rawBump (l r s : ℝ) : ℝ :=
  expNegInvGlue (s-l)*expNegInvGlue (r-s)

private theorem rawBump_smooth (l r : ℝ) : ContDiff ℝ ∞ (rawBump l r) := by
  unfold rawBump
  fun_prop

private theorem rawBump_nonneg (l r s : ℝ) : 0≤rawBump l r s :=
  mul_nonneg (expNegInvGlue.nonneg _) (expNegInvGlue.nonneg _)

private theorem rawBump_pos {l r s : ℝ} (hl : l<s) (hr : s<r) :
    0<rawBump l r s :=
  mul_pos (expNegInvGlue.pos_of_pos (sub_pos.mpr hl))
    (expNegInvGlue.pos_of_pos (sub_pos.mpr hr))

private theorem rawBump_zero_left (l r : ℝ) {s : ℝ} (hs : s≤l) :
    rawBump l r s=0 := by
  simp [rawBump,expNegInvGlue.zero_of_nonpos (sub_nonpos.mpr hs)]

private theorem rawBump_zero_right (l r : ℝ) {s : ℝ} (hs : r≤s) :
    rawBump l r s=0 := by
  simp [rawBump,expNegInvGlue.zero_of_nonpos (sub_nonpos.mpr hs)]

private def bumpIntegral (l r : ℝ) : ℝ := ∫ s in l..r,rawBump l r s

private theorem bumpIntegral_pos {l r : ℝ} (hlr : l<r) :
    0<bumpIntegral l r := by
  apply intervalIntegral.integral_pos hlr (rawBump_smooth l r).continuous.continuousOn
    (fun s _ => rawBump_nonneg l r s)
  exact ⟨(l+r)/2,⟨by linarith,by linarith⟩,rawBump_pos (by linarith) (by linarith)⟩

private def bump (l r s : ℝ) : ℝ := rawBump l r s/bumpIntegral l r

private theorem bump_smooth (l r : ℝ) : ContDiff ℝ ∞ (bump l r) := by
  exact (rawBump_smooth l r).div_const _

private theorem bump_nonneg {l r : ℝ} (hlr : l<r) (s : ℝ) : 0≤bump l r s :=
  div_nonneg (rawBump_nonneg l r s) (bumpIntegral_pos hlr).le

private theorem bump_pos {l r s : ℝ} (hl : l<s) (hr : s<r) : 0<bump l r s :=
  div_pos (rawBump_pos hl hr) (bumpIntegral_pos (hl.trans hr))

private theorem bump_zero_left (l r : ℝ) {s : ℝ} (hs : s≤l) : bump l r s=0 := by
  simp [bump,rawBump_zero_left l r hs]

private theorem bump_zero_right (l r : ℝ) {s : ℝ} (hs : r≤s) : bump l r s=0 := by
  simp [bump,rawBump_zero_right l r hs]

private theorem bump_compact (l r : ℝ) : HasCompactSupport (bump l r) := by
  change IsCompact (tsupport (bump l r))
  apply (isCompact_Icc : IsCompact (Icc l r)).of_isClosed_subset (isClosed_tsupport _)
  apply closure_minimal _ isClosed_Icc
  intro s hs
  constructor
  · by_contra h
    exact hs (bump_zero_left l r (le_of_not_ge h))
  · by_contra h
    exact hs (bump_zero_right l r (le_of_not_ge h))

private theorem bump_integral {l r : ℝ} (hlr : l<r) :
    (∫ s in l..r,bump l r s)=1 := by
  rw [show bump l r=(fun s => rawBump l r s/bumpIntegral l r) by rfl,
    intervalIntegral.integral_div]
  exact div_self (bumpIntegral_pos hlr).ne'

private theorem bump_integral_before (l r a b : ℝ) (ha : a≤l) (hb : b≤l) :
    (∫ s in a..b,bump l r s)=0 := by
  rw [intervalIntegral.integral_congr (g:=fun _ => (0:ℝ))]
  · simp
  · intro s hs
    exact bump_zero_left l r ((hs.2).trans (max_le ha hb))

private theorem bump_integral_after (l r a b : ℝ) (ha : r≤a) (hb : r≤b) :
    (∫ s in a..b,bump l r s)=0 := by
  rw [intervalIntegral.integral_congr (g:=fun _ => (0:ℝ))]
  · simp
  · intro s hs
    exact bump_zero_right l r ((le_min ha hb).trans hs.1)

private theorem bump_integral_full {l r a b : ℝ} (hlr : l<r)
    (ha : a≤l) (hb : r≤b) : (∫ s in a..b,bump l r s)=1 := by
  have hc := (bump_smooth l r).continuous
  have h1 := intervalIntegral.integral_add_adjacent_intervals (μ:=volume)
    (hc.intervalIntegrable a l) (hc.intervalIntegrable l r)
  have h2 := intervalIntegral.integral_add_adjacent_intervals (μ:=volume)
    (hc.intervalIntegrable a r) (hc.intervalIntegrable r b)
  rw [bump_integral_before l r a l ha le_rfl,bump_integral hlr] at h1
  rw [bump_integral_after l r r b le_rfl hb] at h2
  linarith

private theorem rawBump_unit_exp {s : ℝ} (h0 : 0<s) (h1 : s<1) :
    rawBump 0 1 s=Real.exp (-1/(s*(1-s))) := by
  simp only [rawBump,sub_zero,expNegInvGlue,not_le.mpr h0,
    not_le.mpr (sub_pos.mpr h1),ite_false]
  rw [←Real.exp_add]
  congr 1
  field_simp [h0.ne',(sub_pos.mpr h1).ne']
  ring

private theorem rawBump_unit_upper (s : ℝ) :
    rawBump 0 1 s≤Real.exp (-4:ℝ) := by
  by_cases h0 : s≤0
  · rw [rawBump_zero_left 0 1 h0]; exact (Real.exp_pos _).le
  by_cases h1 : 1≤s
  · rw [rawBump_zero_right 0 1 h1]; exact (Real.exp_pos _).le
  have hs0 : 0<s := lt_of_not_ge h0
  have hs1 : s<1 := lt_of_not_ge h1
  have hp : 0<s*(1-s) := mul_pos hs0 (sub_pos.mpr hs1)
  have hfour : 4≤1/(s*(1-s)) := by
    apply (le_div_iff₀ hp).mpr
    nlinarith [sq_nonneg (s-1/2)]
  rw [rawBump_unit_exp hs0 hs1]
  exact Real.exp_le_exp.mpr (by simpa only [neg_div] using neg_le_neg hfour)

private theorem rawBump_unit_lower {s : ℝ} (hs : s∈Icc (1/4:ℝ) (3/4)) :
    Real.exp (-(16/3:ℝ))≤rawBump 0 1 s := by
  have h0 : 0<s := by linarith [hs.1]
  have h1 : s<1 := by linarith [hs.2]
  have hp : 0<s*(1-s) := mul_pos h0 (sub_pos.mpr h1)
  have hbound : 1/(s*(1-s))≤16/3 := by
    apply (div_le_iff₀ hp).mpr
    nlinarith [mul_nonneg (show 0≤s-1/4 by linarith [hs.1])
      (show 0≤3/4-s by linarith [hs.2])]
  rw [rawBump_unit_exp h0 h1]
  exact Real.exp_le_exp.mpr (by simpa only [neg_div] using neg_le_neg hbound)

private theorem bumpIntegral_unit_lower :
    (1/2:ℝ)*Real.exp (-(16/3:ℝ))≤bumpIntegral 0 1 := by
  have hc := (rawBump_smooth 0 1).continuous
  have hin := intervalIntegral.integral_mono_on (by norm_num : (1/4:ℝ)≤3/4)
    (continuous_const.intervalIntegrable (1/4:ℝ) (3/4) :
      IntervalIntegrable (fun _ : ℝ => Real.exp (-(16/3:ℝ))) volume (1/4) (3/4))
    (hc.intervalIntegrable (1/4) (3/4)) (fun s hs => rawBump_unit_lower hs)
  have hout := intervalIntegral.integral_mono_interval (μ:=volume) (by norm_num : (0:ℝ)≤1/4)
    (by norm_num : (1/4:ℝ)≤3/4) (by norm_num : (3/4:ℝ)≤1)
    (Eventually.of_forall fun s => rawBump_nonneg 0 1 s) (hc.intervalIntegrable 0 1)
  have hh := hin.trans hout
  norm_num [bumpIntegral] at hh ⊢
  exact hh

private theorem bump_unit_le_eighteen (s : ℝ) : bump 0 1 s≤18 := by
  have hI := bumpIntegral_pos (by norm_num : (0:ℝ)<1)
  have hE := Real.exp_pos (-(16/3:ℝ))
  have hd : bump 0 1 s≤Real.exp (-4:ℝ)/((1/2:ℝ)*Real.exp (-(16/3:ℝ))) := by
    exact div_le_div₀ (Real.exp_pos (-4:ℝ)).le (rawBump_unit_upper s)
      (mul_pos (by norm_num) hE) bumpIntegral_unit_lower
  have he : Real.exp (-4:ℝ)/((1/2:ℝ)*Real.exp (-(16/3:ℝ)))=
      2*Real.exp (4/3:ℝ) := by
    calc
      _ = 2*(Real.exp (-4:ℝ)/Real.exp (-(16/3:ℝ))) := by ring
      _ = 2*Real.exp ((-4:ℝ)-(-(16/3:ℝ))) := by rw [Real.exp_sub]
      _ = _ := by congr 1; norm_num
  have h13 : Real.exp (4/3:ℝ)≤Real.exp (2:ℝ) := Real.exp_le_exp.mpr (by norm_num)
  have h2 : Real.exp (2:ℝ)<9 := by
    rw [show (2:ℝ)=1+1 by norm_num,Real.exp_add]
    nlinarith [Real.exp_one_lt_three,Real.exp_pos (1:ℝ)]
  rw [he] at hd
  nlinarith

private theorem rawBump_shift (s : ℝ) : rawBump 1 2 s=rawBump 0 1 (s-1) := by
  unfold rawBump
  congr 1 <;> congr 1 <;> ring

private theorem bumpIntegral_shift : bumpIntegral 1 2=bumpIntegral 0 1 := by
  unfold bumpIntegral
  rw [show rawBump 1 2=(fun s => rawBump 0 1 (s-1)) by funext s; exact rawBump_shift s,
    intervalIntegral.integral_comp_sub_right]
  norm_num

private theorem bump_shift (s : ℝ) : bump 1 2 s=bump 0 1 (s-1) := by
  rw [bump,bump,rawBump_shift,bumpIntegral_shift]

private theorem bump_shift_le_eighteen (s : ℝ) : bump 1 2 s≤18 := by
  rw [bump_shift]
  exact bump_unit_le_eighteen _

private def clockEpsilon : ℝ := 1/160
private def densityCoefficient : Fin 2→ℝ := ![1759/640,159/640]
private def clockOffset : Fin 2→ℝ := ![5/8,139/8]
private def density (i : Fin 2) (s : ℝ) : ℝ :=
  clockEpsilon+densityCoefficient i*bump 0 (1/4) s+(1/640)*bump 1 2 s
private def clock (i : Fin 2) (s : ℝ) : ℝ :=
  clockOffset i+RegularArcClock.speedClock (density i) 0 s

private theorem density_smooth (i : Fin 2) : ContDiff ℝ ∞ (density i) := by
  exact (contDiff_const.add (contDiff_const.mul (bump_smooth 0 (1/4)))).add
    (contDiff_const.mul (bump_smooth 1 2))

private theorem density_pos (i : Fin 2) (s : ℝ) : 0<density i s := by
  have ha : 0≤densityCoefficient i := by fin_cases i <;> norm_num [densityCoefficient]
  have hb0 := bump_nonneg (by norm_num : (0:ℝ)<1/4) s
  have hb1 := bump_nonneg (by norm_num : (1:ℝ)<2) s
  unfold density clockEpsilon
  positivity

private theorem density_left (i : Fin 2) {s : ℝ} (hs : s≤0) :
    density i s=clockEpsilon := by
  unfold density
  rw [bump_zero_left 0 (1/4) hs,bump_zero_left 1 2 (show s≤1 by linarith)]
  ring

private theorem density_right (i : Fin 2) {s : ℝ} (hs : 2≤s) :
    density i s=clockEpsilon := by
  unfold density
  rw [bump_zero_right 0 (1/4) (show 1/4≤s by linarith),bump_zero_right 1 2 hs]
  ring

private theorem normalized_density_smooth (i : Fin 2) :
    ContDiff ℝ ∞ (fun s => density i s/clockEpsilon) :=
  (density_smooth i).div_const _

private theorem normalized_density_pos (i : Fin 2) (s : ℝ) :
    0<density i s/clockEpsilon := div_pos (density_pos i s) (by norm_num [clockEpsilon])

private theorem normalized_density_compact (i : Fin 2) :
    HasCompactSupport (fun s => density i s/clockEpsilon-1) := by
  change IsCompact (tsupport (fun s => density i s/clockEpsilon-1))
  apply (isCompact_Icc : IsCompact (Icc (0:ℝ) 2)).of_isClosed_subset (isClosed_tsupport _)
  apply closure_minimal _ isClosed_Icc
  intro s hs
  constructor
  · by_contra h
    have hh := density_left i (le_of_not_ge h)
    exact hs (by simp [hh,clockEpsilon])
  · by_contra h
    have hh := density_right i (le_of_not_ge h)
    exact hs (by simp [hh,clockEpsilon])

private def clockDiffeomorph (i : Fin 2) : ℝ ≃ₘ[ℝ] ℝ :=
  (RegularArcClock.speedClockDiffeomorph (fun s => density i s/clockEpsilon)
    (normalized_density_smooth i) (normalized_density_pos i)
    (normalized_density_compact i) 0).trans
    (TwoBoxConnectorSourceCharts.affineDiffeomorph (clockOffset i) clockEpsilon
      (by norm_num [clockEpsilon]))

private theorem clockDiffeomorph_apply (i : Fin 2) (s : ℝ) :
    clockDiffeomorph i s=clock i s := by
  change clockOffset i+clockEpsilon*RegularArcClock.speedClock
    (fun u => density i u/clockEpsilon) 0 s=clockOffset i+RegularArcClock.speedClock (density i) 0 s
  unfold RegularArcClock.speedClock
  rw [intervalIntegral.integral_div]
  norm_num [clockEpsilon]
  ring

private theorem clock_smooth (i : Fin 2) : ContDiff ℝ ∞ (clock i) :=
  contDiff_const.add (RegularArcClock.speedClock_smooth _ (density_smooth i) 0)

private theorem clock_hasDerivAt (i : Fin 2) (s : ℝ) :
    HasDerivAt (clock i) (density i s) s := by
  convert (hasDerivAt_const s (clockOffset i)).add
    (RegularArcClock.speedClock_hasDerivAt _ (density_smooth i).continuous 0 s) using 1
  · rfl
  · ring

private theorem clock_strictMono (i : Fin 2) : StrictMono (clock i) :=
  strictMono_of_hasDerivAt_pos (clock_hasDerivAt i) (density_pos i)

private theorem clock_integral_formula (i : Fin 2) (s : ℝ) :
    RegularArcClock.speedClock (density i) 0 s=clockEpsilon*s+
      densityCoefficient i*(∫ u in (0:ℝ)..s,bump 0 (1/4) u)+
      (1/640)*(∫ u in (0:ℝ)..s,bump 1 2 u) := by
  have h0 : IntervalIntegrable (fun _ : ℝ => clockEpsilon) volume 0 s :=
    continuous_const.intervalIntegrable 0 s
  have ha : IntervalIntegrable (fun u : ℝ => densityCoefficient i*bump 0 (1/4) u) volume 0 s :=
    (continuous_const.mul (bump_smooth 0 (1/4)).continuous).intervalIntegrable 0 s
  have hb : IntervalIntegrable (fun u : ℝ => (1/640)*bump 1 2 u) volume 0 s :=
    (continuous_const.mul (bump_smooth 1 2).continuous).intervalIntegrable 0 s
  have hsum := intervalIntegral.integral_add (h0.add ha) hb
  have hin := intervalIntegral.integral_add h0 ha
  unfold RegularArcClock.speedClock density
  rw [hsum,hin,intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul]
  simp only [intervalIntegral.integral_const,sub_zero,smul_eq_mul]
  ring

private theorem clock_left (i : Fin 2) {s : ℝ} (hs : s≤0) :
    clock i s=clockOffset i+clockEpsilon*s := by
  rw [clock,clock_integral_formula,
    bump_integral_before 0 (1/4) 0 s le_rfl hs,
    bump_integral_before 1 2 0 s (by norm_num) (by linarith)]
  ring

private theorem clock_right (i : Fin 2) {s : ℝ} (hs : 2≤s) :
    clock i s=clockOffset i+clockEpsilon*s+densityCoefficient i+1/640 := by
  rw [clock,clock_integral_formula,
    bump_integral_full (by norm_num : (0:ℝ)<1/4) le_rfl (by linarith : 1/4≤s),
    bump_integral_full (by norm_num : (1:ℝ)<2) (by norm_num : (0:ℝ)≤1) hs]
  ring

private def fT : ℝ→ℝ := clock 0
private def fM : ℝ→ℝ := clock 1
private def fB (s : ℝ) : ℝ := 51/8+∫ u in (0:ℝ)..s,density 0 (-u)

private theorem fB_reflect (s : ℝ) : fB s=7-fT (-s) := by
  unfold fB fT clock RegularArcClock.speedClock
  rw [intervalIntegral.integral_comp_neg]
  simp only [neg_zero,clockOffset,Matrix.cons_val_zero]
  rw [intervalIntegral.integral_symm]
  ring

private theorem fB_smooth : ContDiff ℝ ∞ fB := by
  have hh : fB=(fun s => 7-fT (-s)) := funext fB_reflect
  rw [hh]
  exact contDiff_const.sub ((clock_smooth 0).comp contDiff_id.neg)

private theorem fB_hasDerivAt (s : ℝ) : HasDerivAt fB (density 0 (-s)) s := by
  have hh : fB=(fun s => 7-fT (-s)) := funext fB_reflect
  rw [hh]
  convert (hasDerivAt_const s (7:ℝ)).sub
    ((clock_hasDerivAt 0 (-s)).comp s (hasDerivAt_id s).neg) using 1
  · rfl
  · ring

private theorem fB_strictMono : StrictMono fB :=
  strictMono_of_hasDerivAt_pos fB_hasDerivAt (fun s => density_pos 0 (-s))

private theorem fT_closed_endpoints : fT (-10)=9/16 ∧ fT 10=55/16 := by
  constructor
  · rw [fT,clock_left 0 (by norm_num)]
    norm_num [clockOffset,clockEpsilon]
  · rw [fT,clock_right 0 (by norm_num)]
    norm_num [clockOffset,clockEpsilon,densityCoefficient]

private theorem fB_closed_endpoints : fB (-10)=57/16 ∧ fB 10=103/16 := by
  simp only [fB_reflect,neg_neg]
  norm_num [fT_closed_endpoints.1,fT_closed_endpoints.2]

private theorem fM_closed_endpoints : fM (-10)=277/16 ∧ fM 10=283/16 := by
  constructor
  · rw [fM,clock_left 1 (by norm_num)]
    norm_num [clockOffset,clockEpsilon]
  · rw [fM,clock_right 1 (by norm_num)]
    norm_num [clockOffset,clockEpsilon,densityCoefficient]

/-- The fixed independent four-crossing m1 diagram. -/
def diagram : Diagram := TwoBoxProjection.decreasingDiagram 1 1

private def bottomClockDiffeomorph : ℝ ≃ₘ[ℝ] ℝ :=
  (((TripleSourceArcs.sourceDilation (-1) (by norm_num)).trans (clockDiffeomorph 0)).trans
    (TripleSourceArcs.sourceDilation (-1) (by norm_num))).trans
    (TwoBoxConnectorSourceCharts.affineDiffeomorph 7 1 (by norm_num))

private theorem bottomClockDiffeomorph_apply (s : ℝ) :
    bottomClockDiffeomorph s=fB s := by
  change 7+1*((-1)*(clockDiffeomorph 0 ((-1)*s)))=fB s
  rw [clockDiffeomorph_apply,fB_reflect]
  simp only [neg_one_mul,one_mul,sub_eq_add_neg,fT]

private def sourceClock : Fin 3→ℝ→ℝ := ![fT,fB,fM]
private def sourceClockDiffeomorph : Fin 3→(ℝ ≃ₘ[ℝ] ℝ) :=
  ![clockDiffeomorph 0,bottomClockDiffeomorph,clockDiffeomorph 1]
private def sourceClockLower : Fin 3→ℝ := ![9/16,57/16,277/16]
private def sourceClockUpper : Fin 3→ℝ := ![55/16,103/16,283/16]

private theorem sourceClockDiffeomorph_apply (i : Fin 3) (s : ℝ) :
    sourceClockDiffeomorph i s=sourceClock i s := by
  fin_cases i
  · exact clockDiffeomorph_apply 0 s
  · exact bottomClockDiffeomorph_apply s
  · exact clockDiffeomorph_apply 1 s

private theorem sourceClock_strictMono (i : Fin 3) : StrictMono (sourceClock i) := by
  fin_cases i
  · exact clock_strictMono 0
  · exact fB_strictMono
  · exact clock_strictMono 1

private theorem sourceClock_lower (i : Fin 3) :
    sourceClock i (-10)=sourceClockLower i := by
  fin_cases i
  · exact fT_closed_endpoints.1
  · exact fB_closed_endpoints.1
  · exact fM_closed_endpoints.1

private theorem sourceClock_upper (i : Fin 3) :
    sourceClock i 10=sourceClockUpper i := by
  fin_cases i
  · exact fT_closed_endpoints.2
  · exact fB_closed_endpoints.2
  · exact fM_closed_endpoints.2

private theorem sourceClock_closed_range (i : Fin 3) {s : ℝ} (hs : s∈Icc (-10:ℝ) 10) :
    sourceClock i s∈Icc (sourceClockLower i) (sourceClockUpper i) := by
  have hl := (sourceClock_strictMono i).monotone hs.1
  have hu := (sourceClock_strictMono i).monotone hs.2
  rw [sourceClock_lower] at hl
  rw [sourceClock_upper] at hu
  exact ⟨hl,hu⟩

private theorem sourceClock_inside (i : Fin 3) {s : ℝ} (hs : s∈Icc (-10:ℝ) 10) :
    sourceClock i s∈Ioo (0:ℝ) 28 := by
  have hh := sourceClock_closed_range i hs
  have hl : 0<sourceClockLower i := by fin_cases i <;> norm_num [sourceClockLower]
  have hu : sourceClockUpper i<28 := by fin_cases i <;> norm_num [sourceClockUpper]
  exact ⟨hl.trans_le hh.1,hh.2.trans_lt hu⟩

local instance : Fact (Module.finrank ℝ ℂ=1+1) := Complex.finrank_real_complex_fact
local instance : ChartedSpace (EuclideanSpace ℝ (Fin 1)) (Submonoid.unitSphere ℂ) :=
  inferInstanceAs (ChartedSpace (EuclideanSpace ℝ (Fin 1)) Circle)

private def angularClockChart : OpenPartialHomeomorph ℝ Circle :=
  TwoBoxConnectorSourceCharts.centeredClockChart 28 14 (by norm_num)

private theorem angularClockChart_source : angularClockChart.source=Ioo (0:ℝ) 28 := by
  dsimp [angularClockChart,TwoBoxConnectorSourceCharts.centeredClockChart]
  norm_num

private theorem angularClockChart_smooth :
    ContMDiffOn 𝓘(ℝ,ℝ) (𝓡 1) ∞ angularClockChart angularClockChart.source :=
  (PeriodicCircleCurve.scaled_exp_contMDiff 28).contMDiffOn

private theorem angularClockChart_inverse_smooth :
    ContMDiffOn (𝓡 1) 𝓘(ℝ,ℝ) ∞ angularClockChart.symm angularClockChart.target := by
  change ContMDiffOn (𝓡 1) 𝓘(ℝ,ℝ) ∞
    (fun z : Circle => 14+28/(2*Real.pi)*Complex.arg
      (((Circle.exp (2*Real.pi/28*14))⁻¹*z : Circle) : ℂ))
    {z | (((Circle.exp (2*Real.pi/28*14))⁻¹*z : Circle) : ℂ)∈Complex.slitPlane}
  intro z hz
  have hr : ContMDiff (𝓡 1) (𝓡 1) ∞
      (fun z : Circle => (Circle.exp (2*Real.pi/28*14))⁻¹*z) :=
    contMDiff_const.mul contMDiff_id
  have hi := (TripleSourceArcs.circle_arg_contMDiffAt hz).comp z hr.contMDiffAt
  have ha : ContDiff ℝ ∞ (fun x : ℝ => (14:ℝ)+28/(2*Real.pi)*x) := by fun_prop
  exact (ha.contMDiff.contMDiffAt.comp z hi).contMDiffWithinAt

/-- Three literal disjoint source arcs of the frozen independent m1 curve. -/
def arc (i : Fin 3) : SourceArc := by
  let L := sourceClockDiffeomorph i
  let c := angularClockChart
  let e := L.toHomeomorph.toOpenPartialHomeomorph.trans c
  let a := e.restrOpen (Ioo (-10:ℝ) 10) isOpen_Ioo
  have hs : a.source=Ioo (-10:ℝ) 10 := by
    ext s
    change (s∈e.source ∧ s∈Ioo (-10:ℝ) 10) ↔ s∈Ioo (-10:ℝ) 10
    refine ⟨And.right,fun h => ⟨?_,h⟩⟩
    change s∈(univ : Set ℝ) ∧ L s∈c.source
    refine ⟨mem_univ _,?_⟩
    rw [angularClockChart_source,sourceClockDiffeomorph_apply]
    exact sourceClock_inside i ⟨h.1.le,h.2.le⟩
  have he : ContMDiffOn 𝓘(ℝ,ℝ) (𝓡 1) ∞ e e.source :=
    angularClockChart_smooth.comp (L.contMDiff.contMDiffOn.mono inter_subset_left) inter_subset_right
  have hi : ContMDiffOn (𝓡 1) 𝓘(ℝ,ℝ) ∞ e.symm e.target :=
    L.symm.contMDiff.comp_contMDiffOn (angularClockChart_inverse_smooth.mono inter_subset_left)
  exact ⟨a,hs,he.mono inter_subset_left,hi.mono inter_subset_left⟩

private theorem arc_apply (i : Fin 3) (s : ℝ) :
    (arc i).chart s=Circle.exp (2*Real.pi/28*sourceClock i s) := by
  change Circle.exp (2*Real.pi/28*sourceClockDiffeomorph i s)=_
  rw [sourceClockDiffeomorph_apply]

/-- Actual closed clocks are disjoint before passing to the source circle. -/
theorem arc_disjoint (i j : Fin 3) (hij : i≠j) :
    Disjoint (arc i).chart.target (arc j).chart.target := by
  apply Set.disjoint_left.mpr
  intro z hi hj
  let si := (arc i).chart.symm z
  let sj := (arc j).chart.symm z
  have hsi : si∈Ioo (-10:ℝ) 10 := (arc i).source_eq ▸ (arc i).chart.map_target hi
  have hsj : sj∈Ioo (-10:ℝ) 10 := (arc j).source_eq ▸ (arc j).chart.map_target hj
  have hzi : angularClockChart (sourceClock i si)=z := by
    change Circle.exp (2*Real.pi/28*sourceClock i si)=z
    rw [←arc_apply]
    exact (arc i).chart.right_inv hi
  have hzj : angularClockChart (sourceClock j sj)=z := by
    change Circle.exp (2*Real.pi/28*sourceClock j sj)=z
    rw [←arc_apply]
    exact (arc j).chart.right_inv hj
  have heq : sourceClock i si=sourceClock j sj := angularClockChart.injOn
    (angularClockChart_source.symm ▸ sourceClock_inside i ⟨hsi.1.le,hsi.2.le⟩)
    (angularClockChart_source.symm ▸ sourceClock_inside j ⟨hsj.1.le,hsj.2.le⟩)
    (hzi.trans hzj.symm)
  have hir := sourceClock_closed_range i ⟨hsi.1.le,hsi.2.le⟩
  have hjr := sourceClock_closed_range j ⟨hsj.1.le,hsj.2.le⟩
  fin_cases i <;> fin_cases j
  all_goals norm_num [sourceClockLower,sourceClockUpper,sourceClock] at hir hjr heq
  all_goals first | exact hij rfl | linarith

private def p : ℝ→Plane :=
  TwoBoxProjection.periodicPlane (decreasingWord 1) (decreasingWord 1)

private theorem p_smooth : ContDiff ℝ ∞ p :=
  TwoBoxProjection.periodicPlane_smooth _ _

private theorem p_curve (t : ℝ) : p t=diagram.curve (Circle.exp (2*Real.pi/28*t)) :=
  (TwoBoxProjection.projectedPlane_scaled_exp (decreasingWord 1) (decreasingWord 1) t).symm

private def T (s : ℝ) : Plane := p (fT s)
private def Btm (s : ℝ) : Plane := p (fB s)
private def M (s : ℝ) : Plane := p (fM s)

private theorem T_smooth : ContDiff ℝ ∞ T := p_smooth.comp (clock_smooth 0)
private theorem Btm_smooth : ContDiff ℝ ∞ Btm := p_smooth.comp fB_smooth
private theorem M_smooth : ContDiff ℝ ∞ M := p_smooth.comp (clock_smooth 1)

private theorem arc_curve (i : Fin 3) (s : ℝ) :
    diagram.curve ((arc i).chart s)=![T,Btm,M] i s := by
  rw [arc_apply,←p_curve]
  fin_cases i <;> rfl

private def sigma (y : ℝ) : ℝ := Real.sqrt (1+y^2)

private theorem sigma_pos (y : ℝ) : 0<sigma y := by
  exact Real.sqrt_pos.mpr (by positivity)

private theorem sigma_sq (y : ℝ) : (sigma y)^2=1+y^2 :=
  Real.sq_sqrt (by positivity)

private theorem sigma_smooth : ContDiff ℝ ∞ sigma := by
  exact (contDiff_const.add (contDiff_id.pow 2)).sqrt (fun y => by positivity)

private theorem sigma_reflect (y : ℝ) : sigma (-y)=sigma y := by
  simp [sigma]

private theorem sigma_hasDerivAt (y : ℝ) : HasDerivAt sigma (y/sigma y) y := by
  have hh := ((hasDerivAt_const y (1:ℝ)).add ((hasDerivAt_id y).pow 2)).sqrt
    (show (1:ℝ)+y^2≠0 by positivity)
  convert hh using 1
  · rfl
  · dsimp [sigma]
    field_simp
    ring

private theorem sigma_deriv_abs_le_one (y : ℝ) : |deriv sigma y|≤1 := by
  rw [(sigma_hasDerivAt y).deriv,abs_div,abs_of_pos (sigma_pos y)]
  apply (div_le_one (sigma_pos y)).mpr
  have hσ := sigma_sq y
  have ha := sq_abs y
  nlinarith [abs_nonneg y,sigma_pos y]

private theorem tau_half : tau (1/2:ℝ)=1/2 := by
  have hh := tau_reflect (1/2:ℝ)
  norm_num at hh
  linarith

private theorem tau_strictMonoOn : StrictMonoOn tau (Icc (0:ℝ) 1) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc 0 1) Real.smoothTransition.continuous.continuousOn
  intro x hx
  rw [interior_Icc] at hx
  rw [tau_deriv]
  exact tauSlope_pos hx.1 hx.2

private theorem tau_eq_odds {x : ℝ} (h0 : 0<x) (h1 : x<1) :
    tau x=1/(1+Real.exp (x⁻¹-(1-x)⁻¹)) := by
  have hy : 0<1-x := sub_pos.mpr h1
  have hprod : Real.exp (-x⁻¹)*Real.exp (x⁻¹-(1-x)⁻¹)=Real.exp (-(1-x)⁻¹) := by
    rw [←Real.exp_add]
    congr 1
    ring
  have hden : 0<Real.exp (-x⁻¹)+Real.exp (-(1-x)⁻¹) := by positivity
  have hden2 : 0<1+Real.exp (x⁻¹-(1-x)⁻¹) := by positivity
  change expNegInvGlue x/(expNegInvGlue x+expNegInvGlue (1-x))=_
  simp only [expNegInvGlue,not_le.mpr h0,not_le.mpr hy,ite_false]
  apply (div_eq_div_iff hden.ne' hden2.ne').mpr
  nlinarith [hprod]

private theorem tau_quarter_formula : tau (1/4:ℝ)=1/(1+Real.exp (8/3:ℝ)) := by
  rw [tau_eq_odds (by norm_num) (by norm_num)]
  norm_num

private theorem tau_three_eighths_formula : tau (3/8:ℝ)=1/(1+Real.exp (16/15:ℝ)) := by
  rw [tau_eq_odds (by norm_num) (by norm_num)]
  norm_num

private theorem tau_quarter_lt_third : tau (1/4:ℝ)<1/3 := by
  have he : 2<Real.exp (8/3:ℝ) :=
    Real.exp_one_gt_two.trans (Real.exp_lt_exp.mpr (by norm_num))
  rw [tau_quarter_formula]
  exact (div_lt_iff₀ (by positivity : (0:ℝ)<1+Real.exp (8/3:ℝ))).mpr (by linarith)

private theorem tau_three_eighths_lt_third : tau (3/8:ℝ)<1/3 := by
  have he : 2<Real.exp (16/15:ℝ) :=
    Real.exp_one_gt_two.trans (Real.exp_lt_exp.mpr (by norm_num))
  rw [tau_three_eighths_formula]
  exact (div_lt_iff₀ (by positivity : (0:ℝ)<1+Real.exp (16/15:ℝ))).mpr (by linarith)

private def c0 : ℝ := Real.cos (Real.pi*tau (1/4:ℝ))
private def c1 : ℝ := Real.cos (Real.pi*tau (3/8:ℝ))

private theorem c0_gt_half : (1/2:ℝ)<c0 := by
  have hc := Real.cos_lt_cos_of_nonneg_of_le_pi
    (mul_nonneg Real.pi_pos.le (Real.smoothTransition.nonneg (1/4:ℝ)))
    (by linarith [Real.pi_pos] : Real.pi/3≤Real.pi)
    (by nlinarith [Real.pi_pos,tau_quarter_lt_third] : Real.pi*tau (1/4:ℝ)<Real.pi/3)
  simpa [c0,Real.cos_pi_div_three] using hc

private theorem c1_gt_half : (1/2:ℝ)<c1 := by
  have hc := Real.cos_lt_cos_of_nonneg_of_le_pi
    (mul_nonneg Real.pi_pos.le (Real.smoothTransition.nonneg (3/8:ℝ)))
    (by linarith [Real.pi_pos] : Real.pi/3≤Real.pi)
    (by nlinarith [Real.pi_pos,tau_three_eighths_lt_third] : Real.pi*tau (3/8:ℝ)<Real.pi/3)
  simpa [c1,Real.cos_pi_div_three] using hc

private theorem c1_lt_c0 : c1<c0 := by
  have ht : tau (1/4:ℝ)<tau (3/8:ℝ) :=
    tau_strictMonoOn ⟨by norm_num,by norm_num⟩ ⟨by norm_num,by norm_num⟩ (by norm_num)
  exact Real.cos_lt_cos_of_nonneg_of_le_pi
    (mul_nonneg Real.pi_pos.le (Real.smoothTransition.nonneg (1/4:ℝ)))
    (by nlinarith [Real.pi_pos,Real.smoothTransition.le_one (3/8:ℝ)] :
      Real.pi*tau (3/8:ℝ)≤Real.pi)
    (mul_lt_mul_of_pos_left ht Real.pi_pos)

private def xTpos (y : ℝ) : ℝ := 3+Real.cos (Real.pi*tau (2*y))
private def xMpos (y : ℝ) : ℝ := 3-Real.cos (Real.pi*tau (2*y))

private theorem xTpos_smooth : ContDiff ℝ ∞ xTpos := by
  unfold xTpos tau
  fun_prop

private theorem xMpos_smooth : ContDiff ℝ ∞ xMpos := by
  unfold xMpos tau
  fun_prop

private theorem xTpos_strictAntiOn : StrictAntiOn xTpos (Icc (0:ℝ) (1/2)) := by
  intro x hx y hy hxy
  have ht : tau (2*x)<tau (2*y) := tau_strictMonoOn
    ⟨by linarith [hx.1],by linarith [hx.2]⟩
    ⟨by linarith [hy.1],by linarith [hy.2]⟩ (by linarith)
  have hc := Real.cos_lt_cos_of_nonneg_of_le_pi
    (mul_nonneg Real.pi_pos.le (Real.smoothTransition.nonneg (2*x)))
    (by nlinarith [Real.pi_pos,Real.smoothTransition.le_one (2*y)] :
      Real.pi*tau (2*y)≤Real.pi) (mul_lt_mul_of_pos_left ht Real.pi_pos)
  unfold xTpos
  linarith

private theorem xMpos_strictMonoOn : StrictMonoOn xMpos (Icc (0:ℝ) (1/2)) := by
  intro x hx y hy hxy
  have hh := xTpos_strictAntiOn hx hy hxy
  unfold xTpos at hh
  unfold xMpos
  linarith

private theorem xMpos_hasDerivAt (y : ℝ) : HasDerivAt xMpos
    (2*Real.pi*tauSlope (2*y)*Real.sin (Real.pi*tau (2*y))) y := by
  have hh := ((tau_hasDerivAt (2*y)).comp y ((hasDerivAt_id y).const_mul 2)).const_mul Real.pi
  convert (hasDerivAt_const y (3:ℝ)).sub hh.cos using 1
  · rfl
  · simp only [Function.comp_apply]
    ring

private theorem xMpos_deriv_pos {y : ℝ} (h0 : 0<y) (h1 : y<1/2) :
    0<deriv xMpos y := by
  have ht0 := Real.smoothTransition.pos_of_pos (show 0<2*y by linarith)
  have ht1 := Real.smoothTransition.lt_one_of_lt_one (show 2*y<1 by linarith)
  have hs := Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos ht0)
    (by nlinarith [Real.pi_pos,ht1] : Real.pi*tau (2*y)<Real.pi)
  rw [(xMpos_hasDerivAt y).deriv]
  exact mul_pos (mul_pos (mul_pos (by norm_num) Real.pi_pos)
    (tauSlope_pos (by linarith) (by linarith))) hs

private theorem alpha_exists : ∃ a : ℝ,0<a ∧ ∀ y∈Icc (1/4:ℝ) (2/5),a≤deriv xMpos y := by
  have hd : ContDiff ℝ ∞ (deriv xMpos) := (contDiff_infty_iff_deriv.mp xMpos_smooth).2
  obtain ⟨y,hy,hmin⟩ := (isCompact_Icc : IsCompact (Icc (1/4:ℝ) (2/5))).exists_isMinOn
    ⟨1/4,by norm_num⟩ hd.continuous.continuousOn
  refine ⟨deriv xMpos y,xMpos_deriv_pos (by linarith [hy.1]) (by linarith [hy.2]),?_⟩
  exact hmin

private def alpha : ℝ := Classical.choose alpha_exists
private theorem alpha_pos : 0<alpha := (Classical.choose_spec alpha_exists).1
private theorem alpha_le {y : ℝ} (hy : y∈Icc (1/4:ℝ) (2/5)) : alpha≤deriv xMpos y :=
  (Classical.choose_spec alpha_exists).2 y hy

private theorem sigma_strictMonoOn : StrictMonoOn sigma (Ici (0:ℝ)) := by
  intro x hx y hy hxy
  simp only [mem_Ici] at hx hy
  apply Real.sqrt_lt_sqrt (by positivity : (0:ℝ)≤1+x^2)
  nlinarith

private theorem sigma_zero : sigma 0=1 := by norm_num [sigma]
private theorem sigma_gt_one {y : ℝ} (hy : 0<y) : 1<sigma y := by
  have hh := sigma_strictMonoOn (show (0:ℝ)∈Ici 0 by simp) hy.le hy
  simpa only [sigma_zero] using hh

private theorem c0_lt_one : c0<1 := by
  have ht := Real.smoothTransition.pos_of_pos (by norm_num : (0:ℝ)<1/4)
  have hc := Real.cos_lt_cos_of_nonneg_of_le_pi (by norm_num : (0:ℝ)≤0)
    (by nlinarith [Real.pi_pos,Real.smoothTransition.le_one (1/4:ℝ)] :
      Real.pi*tau (1/4:ℝ)≤Real.pi) (mul_pos Real.pi_pos ht)
  simpa [c0] using hc

private theorem xTpos_tenth_gt_three : (3:ℝ)<xTpos (1/10:ℝ) := by
  have hh := xTpos_strictAntiOn (by norm_num : (1/10:ℝ)∈Icc 0 (1/2))
    (by norm_num : (1/8:ℝ)∈Icc 0 (1/2)) (by norm_num)
  have he : xTpos (1/8:ℝ)=3+c0 := by norm_num [xTpos,c0]
  rw [he] at hh
  linarith [c0_gt_half]

private def guardH : ℝ := (xTpos (1/10)-3)/(2*(sigma (1/10)-1))
private def guardCap : ℝ := (1-c0)/(2*(Real.sqrt 50-Real.sqrt 2))
private def guardQGap : ℝ := (c0-c1)/(2*(sigma 1-sigma (3/16)))
private def guardRadial : ℝ := (xTpos (3/20)-xTpos (7/40))/(2*(sigma (7/20)-sigma (7/40)))
private def guardUpper : ℝ := (xMpos (3/8)-xMpos (7/20))/(2*(sigma 1-sigma (7/20)))

private theorem guardH_pos : 0<guardH := by
  exact div_pos (sub_pos.mpr xTpos_tenth_gt_three)
    (mul_pos (by norm_num) (sub_pos.mpr (sigma_gt_one (by norm_num))))

private theorem guardCap_pos : 0<guardCap := by
  have hs : Real.sqrt (2:ℝ)<Real.sqrt (50:ℝ) := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  exact div_pos (sub_pos.mpr c0_lt_one) (mul_pos (by norm_num) (sub_pos.mpr hs))

private theorem guardQGap_pos : 0<guardQGap := by
  have hs : sigma (3/16:ℝ)<sigma 1 :=
    sigma_strictMonoOn (by norm_num) (by norm_num) (by norm_num)
  exact div_pos (sub_pos.mpr c1_lt_c0) (mul_pos (by norm_num) (sub_pos.mpr hs))

private theorem guardRadial_pos : 0<guardRadial := by
  have ht : xTpos (7/40:ℝ)<xTpos (3/20:ℝ) :=
    xTpos_strictAntiOn (by norm_num) (by norm_num) (by norm_num)
  have hs : sigma (7/40:ℝ)<sigma (7/20:ℝ) :=
    sigma_strictMonoOn (by norm_num) (by norm_num) (by norm_num)
  exact div_pos (sub_pos.mpr ht) (mul_pos (by norm_num) (sub_pos.mpr hs))

private theorem guardUpper_pos : 0<guardUpper := by
  have ht : xMpos (7/20:ℝ)<xMpos (3/8:ℝ) :=
    xMpos_strictMonoOn (by norm_num) (by norm_num) (by norm_num)
  have hs : sigma (7/20:ℝ)<sigma 1 :=
    sigma_strictMonoOn (by norm_num) (by norm_num) (by norm_num)
  exact div_pos (sub_pos.mpr ht) (mul_pos (by norm_num) (sub_pos.mpr hs))

private def guardValues : Fin 8→ℝ :=
  ![1/(1024*Real.pi),1/1000,alpha/2,guardH,guardCap,guardQGap,guardRadial,guardUpper]

private theorem guardValues_pos (i : Fin 8) : 0<guardValues i := by
  fin_cases i
  · exact div_pos (by norm_num) (mul_pos (by norm_num) Real.pi_pos)
  · norm_num [guardValues]
  · exact div_pos alpha_pos (by norm_num)
  · exact guardH_pos
  · exact guardCap_pos
  · exact guardQGap_pos
  · exact guardRadial_pos
  · exact guardUpper_pos

private def e : ℝ := (1/4)*Finset.univ.inf' Finset.univ_nonempty guardValues

private theorem e_pos : 0<e := by
  unfold e
  apply mul_pos (by norm_num)
  exact (Finset.lt_inf'_iff _).mpr (fun i _ => guardValues_pos i)

private theorem e_le_guard (i : Fin 8) : e≤(1/4)*guardValues i := by
  exact mul_le_mul_of_nonneg_left (Finset.inf'_le _ (Finset.mem_univ i)) (by norm_num)

private theorem e_le_one_thousandth : e≤1/1000 := by
  have hh := e_le_guard 1
  norm_num [guardValues] at hh
  linarith

private theorem e_le_pi_bound : e≤1/(1024*Real.pi) := by
  have hh := e_le_guard 0
  have hp : 0<1/(1024*Real.pi) := div_pos (by norm_num) (mul_pos (by norm_num) Real.pi_pos)
  change e≤(1/4)*(1/(1024*Real.pi)) at hh
  linarith

private theorem p_piece (i : Fin 8) {s : ℝ}
    (hs : s∈Icc 0 (TwoBoxClosedCurve.arcLength i)) :
    p (TwoBoxClosedCurve.arcOffset i+s)=TwoBoxProjection.project
      (TwoBoxClosedCurve.prescribedArc (decreasingWord 1) (decreasingWord 1) i s) := by
  rw [p_curve]
  change TwoBoxProjection.project (TwoBoxClosedCurve.circleCurve (decreasingWord 1)
    (decreasingWord 1) (Circle.exp (2*Real.pi/28*(TwoBoxClosedCurve.arcOffset i+s))))=_
  rw [TwoBoxClosedCurve.circleCurve_scaled_exp_arc _ _ i hs]

private theorem p_K {t : ℝ} (ht : t∈Icc (0:ℝ) 1) :
    p t=TwoBoxProjection.project (TwoBoxTangleClosure.leftBox (decreasingWord 1) 0 t) := by
  have hh := p_piece (0:Fin 8) (s:=t) (by simpa [TwoBoxClosedCurve.arcLength] using ht)
  simpa [TwoBoxClosedCurve.arcOffset,TwoBoxClosedCurve.prescribedArc,
    TwoBoxClosedCurve.pairIndex,TwoBoxClosedCurve.directedBox] using hh

private theorem p_U {t : ℝ} (ht : t∈Icc (1:ℝ) 3) :
    p t=TwoBoxProjection.project (TwoBoxTangleClosure.upperConnection (t-1)) := by
  have hh := p_piece (1:Fin 8) (s:=t-1)
    (by norm_num [TwoBoxClosedCurve.arcLength,TwoBoxClosedCurve.pairIndex,
      TwoBoxClosedCurve.connectionLength]; constructor <;> linarith [ht.1,ht.2])
  simpa [TwoBoxClosedCurve.arcOffset,TwoBoxClosedCurve.prescribedArc,
    TwoBoxClosedCurve.pairIndex,TwoBoxClosedCurve.actualConnection] using hh

private theorem p_Lupper {t : ℝ} (ht : t∈Icc (3:ℝ) 4) :
    p t=TwoBoxProjection.project (TwoBoxTangleClosure.rightBox (decreasingWord 1) 0 (4-t)) := by
  have hh := p_piece (2:Fin 8) (s:=t-3)
    (by norm_num [TwoBoxClosedCurve.arcLength]; constructor <;> linarith [ht.1,ht.2])
  convert hh using 1
  · simp [TwoBoxClosedCurve.arcOffset]
  · simp [TwoBoxClosedCurve.prescribedArc,TwoBoxClosedCurve.pairIndex,
      TwoBoxClosedCurve.directedBox]
    congr 2
    ring

private theorem p_Llower {t : ℝ} (ht : t∈Icc (17:ℝ) 18) :
    p t=TwoBoxProjection.project (TwoBoxTangleClosure.rightBox (decreasingWord 1) 1 (t-17)) := by
  have hh := p_piece (6:Fin 8) (s:=t-17)
    (by norm_num [TwoBoxClosedCurve.arcLength]; constructor <;> linarith [ht.1,ht.2])
  simpa [TwoBoxClosedCurve.arcOffset,TwoBoxClosedCurve.prescribedArc,
    TwoBoxClosedCurve.pairIndex,TwoBoxClosedCurve.directedBox] using hh

private theorem T_zero : T 0=![-11/4,0] := by
  have hc := TwoBoxProjection.projectedPlane_crossingSource (decreasingWord 1) (decreasingWord 1)
    (Sum.inl (1:Fin 2) : TwoBoxProjection.CrossingIndex 1 1) 0
  have hclock : fT 0=5/8 := by simp [fT,clock,clockOffset]
  rw [T,hclock,p_curve]
  change TwoBoxProjection.projectedPlane (decreasingWord 1) (decreasingWord 1)
    (Circle.exp (2*Real.pi/28*(5/8)))=![-11/4,0]
  convert hc using 1
  · congr 2
    norm_num [TwoBoxProjection.crossingSource,TwoBoxProjection.crossingClock,TwoBoxProjection.cellSource]
  · norm_num [TwoBoxProjection.crossingPlane,TwoBoxProjection.cellSource]

private def b : ℝ := -11/4-e
private def qLocal (s : ℝ) : ℝ := T s 0-e*sigma (T s 1)-b

private theorem qLocal_smooth : ContDiff ℝ ∞ qLocal := by
  exact ((contDiff_apply ℝ ℝ 0).comp T_smooth).sub
    (contDiff_const.mul (sigma_smooth.comp ((contDiff_apply ℝ ℝ 1).comp T_smooth))) |>.sub contDiff_const

private theorem qLocal_zero : qLocal 0=0 := by
  simp [qLocal,T_zero,b,sigma_zero]

private theorem T_padded_clock_bounds {s : ℝ} (hs : s∈Icc (-12:ℝ) 12) :
    fT s∈Icc (11/20:ℝ) (69/20) := by
  have hl := (clock_strictMono 0).monotone hs.1
  have hu := (clock_strictMono 0).monotone hs.2
  rw [clock_left 0 (by norm_num)] at hl
  rw [clock_right 0 (s:=12) (by norm_num)] at hu
  norm_num [clockOffset,clockEpsilon,densityCoefficient] at hl hu
  exact ⟨hl,hu⟩

private theorem M_padded_clock_bounds {s : ℝ} (hs : s∈Icc (-11:ℝ) 11) :
    fM s∈Icc (2769/160:ℝ) (2831/160) := by
  have hl := (clock_strictMono 1).monotone hs.1
  have hu := (clock_strictMono 1).monotone hs.2
  rw [clock_left 1 (by norm_num)] at hl
  rw [clock_right 1 (s:=11) (by norm_num)] at hu
  norm_num [clockOffset,clockEpsilon,densityCoefficient] at hl hu
  exact ⟨hl,hu⟩

private theorem M_padded_y_bounds {s : ℝ} (hs : s∈Icc (-11:ℝ) 11) :
    |M s 1|≤31/80 := by
  have hc := M_padded_clock_bounds hs
  have ht : fM s∈Icc (17:ℝ) 18 := ⟨by linarith [hc.1],by linarith [hc.2]⟩
  rw [M,p_Llower ht]
  change |2*(fM s-17)-1|≤31/80
  exact abs_le.mpr ⟨by linarith [hc.1],by linarith [hc.2]⟩

private theorem deriv_eq_of_eqOn_closed {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : ℝ→E} {a c t : ℝ} (hac : a<c) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (heq : EqOn f g (Icc a c)) (ht : t∈Icc a c) : deriv f t=deriv g t := by
  have hdF := (hf.differentiable (by simp) t).hasDerivAt.hasDerivWithinAt (s:=Icc a c)
  have hdG := (hg.differentiable (by simp) t).hasDerivAt.hasDerivWithinAt (s:=Icc a c)
  have hdG' : HasDerivWithinAt f (deriv g t) (Icc a c) t := hdG.congr_of_mem heq ht
  exact UniqueDiffWithinAt.eq_deriv (Icc a c) (uniqueDiffOn_Icc hac t ht) hdF hdG'

private theorem normalizedPhase_m1 (s : ℝ) :
    NormalizedIntegerTangle.normalizedPhase (decreasingWord 1) s=
      -Real.pi*(tau (4*s-1)+tau (4*s-2)) := by
  simp [NormalizedIntegerTangle.normalizedPhase,NormalizedIntegerTangle.sourceClock,
    IntegerTwistTangle.phase,decreasingWord,constantWord,HalfTurn.coefficient,Fin.sum_univ_two,tau]
  ring

private def xTeven (y : ℝ) : ℝ := 3+Real.cos (Real.pi*(tau (2*y)+tau (-2*y)))
private def xMeven (y : ℝ) : ℝ := 3-Real.cos (Real.pi*(tau (2*y)+tau (-2*y)))

private theorem xTeven_smooth : ContDiff ℝ ∞ xTeven := by unfold xTeven tau; fun_prop
private theorem xMeven_smooth : ContDiff ℝ ∞ xMeven := by unfold xMeven tau; fun_prop

private theorem xTeven_reflect (y : ℝ) : xTeven (-y)=xTeven y := by
  unfold xTeven
  congr 2
  ring_nf

private theorem xMeven_reflect (y : ℝ) : xMeven (-y)=xMeven y := by
  unfold xMeven
  congr 2
  ring_nf

private theorem xTeven_eq_pos {y : ℝ} (hy : 0≤y) : xTeven y=xTpos y := by
  unfold xTeven xTpos
  rw [tau_zero_of_nonpos (by linarith : -2*y≤0)]
  simp

private theorem xMeven_eq_pos {y : ℝ} (hy : 0≤y) : xMeven y=xMpos y := by
  unfold xMeven xMpos
  rw [tau_zero_of_nonpos (by linarith : -2*y≤0)]
  simp

private theorem cos_normalizedPhase_m1 (s : ℝ) :
    Real.cos (NormalizedIntegerTangle.normalizedPhase (decreasingWord 1) s)=
      -Real.cos (Real.pi*(tau (2*(2*s-1))+tau (-2*(2*s-1)))) := by
  rw [normalizedPhase_m1]
  have ha : 4*s-1=1-(-2*(2*s-1)) := by ring
  have hb : 4*s-2=2*(2*s-1) := by ring
  rw [ha,hb,tau_reflect,neg_mul,Real.cos_neg]
  have he : Real.pi*(1-tau (-2*(2*s-1))+tau (2*(2*s-1)))=
      Real.pi*(tau (2*(2*s-1))-tau (-2*(2*s-1)))+Real.pi := by ring
  rw [he,Real.cos_add_pi]
  by_cases hy : 0≤2*s-1
  · have hz := Real.smoothTransition.zero_of_nonpos (show -2*(2*s-1)≤0 by linarith)
    simp only [hz,sub_zero,add_zero]
  · have hz := Real.smoothTransition.zero_of_nonpos (show 2*(2*s-1)≤0 by linarith)
    simp only [hz,zero_sub,zero_add,mul_neg,Real.cos_neg]

private theorem p_Lupper_even {t : ℝ} (ht : t∈Icc (3:ℝ) 4) :
    p t=![xTeven (7-2*t),7-2*t] := by
  rw [p_Lupper ht]
  ext i
  fin_cases i
  · norm_num [TwoBoxProjection.project,TwoBoxTangleClosure.rightBox,TwoBoxTangleClosure.rightPlacement,
      NormalizedIntegerTangle.normalizedMap,SmoothTwistBox.strandSign]
    rw [cos_normalizedPhase_m1]
    unfold xTeven
    ring_nf
  · change 2*(4-t)-1=7-2*t
    ring

private theorem p_Llower_even {t : ℝ} (ht : t∈Icc (17:ℝ) 18) :
    p t=![xMeven (2*t-35),2*t-35] := by
  rw [p_Llower ht]
  ext i
  fin_cases i
  · norm_num [TwoBoxProjection.project,TwoBoxTangleClosure.rightBox,TwoBoxTangleClosure.rightPlacement,
      NormalizedIntegerTangle.normalizedMap,SmoothTwistBox.strandSign]
    rw [cos_normalizedPhase_m1]
    unfold xMeven
    congr 2
    ring_nf
  · change 2*(t-17)-1=2*t-35
    ring

private theorem p_K_positiveHalf {t : ℝ} (ht : t∈Icc (1/2:ℝ) 1) :
    p t=![-4+2*t,-Real.cos (Real.pi*tau (4*t-2))] := by
  rw [p_K ⟨by linarith [ht.1],ht.2⟩]
  ext i
  fin_cases i
  · change 2*t-1-3=-4+2*t
    ring
  · norm_num [TwoBoxProjection.project,TwoBoxTangleClosure.leftBox,TwoBoxTangleClosure.leftPlacement,
      NormalizedIntegerTangle.normalizedMap,SmoothTwistBox.strandSign]
    rw [normalizedPhase_m1,tau_one_of_one_le (by linarith [ht.1]),neg_mul]
    rw [Real.cos_neg]
    have he : Real.pi*(1+tau (4*t-2))=Real.pi*tau (4*t-2)+Real.pi := by ring
    rw [he,Real.cos_add_pi]

private theorem M_padded_coordinates {s : ℝ} (hs : s∈Icc (-11:ℝ) 11) :
    M s=![xMeven (2*fM s-35),2*fM s-35] := by
  have hc := M_padded_clock_bounds hs
  exact p_Llower_even ⟨by linarith [hc.1],by linarith [hc.2]⟩

private def xi (x : Plane) : ℝ := x 0-e*sigma (x 1)
private def rawXi (t : ℝ) : ℝ := xi (p t)
private def Kstrip (t : ℝ) : Plane := ![-4+2*t,-Real.cos (Real.pi*tau (4*t-2))]
private def Ustrip (t : ℝ) : Plane := TwoBoxProjection.project (TwoBoxTangleClosure.upperConnection (t-1))
private def Lstrip (t : ℝ) : Plane := ![xTpos (7-2*t),7-2*t]

private theorem xi_smooth : ContDiff ℝ ∞ xi :=
  (contDiff_apply ℝ ℝ 0).sub (contDiff_const.mul (sigma_smooth.comp (contDiff_apply ℝ ℝ 1)))
private theorem rawXi_smooth : ContDiff ℝ ∞ rawXi := xi_smooth.comp p_smooth
private theorem Kstrip_smooth : ContDiff ℝ ∞ Kstrip := by
  apply contDiff_pi.mpr
  intro i
  fin_cases i
  · change ContDiff ℝ ∞ (fun t : ℝ => -4+2*t)
    fun_prop
  · change ContDiff ℝ ∞ (fun t : ℝ => -Real.cos (Real.pi*tau (4*t-2)))
    unfold tau
    fun_prop

private theorem Ustrip_smooth : ContDiff ℝ ∞ Ustrip :=
  TwoBoxProjection.project_smooth.comp (TwoBoxTangleClosure.upperConnection_smooth.comp
    (contDiff_id.sub contDiff_const))
private theorem Lstrip_smooth : ContDiff ℝ ∞ Lstrip := by
  apply contDiff_pi.mpr
  intro i
  fin_cases i
  · exact xTpos_smooth.comp (contDiff_const.sub (contDiff_const.mul contDiff_id))
  · exact contDiff_const.sub (contDiff_const.mul contDiff_id)

private theorem sigma_quotient_abs_le (y : ℝ) : |y/sigma y|≤1 := by
  have hh := sigma_deriv_abs_le_one y
  rw [(sigma_hasDerivAt y).deriv] at hh
  exact hh

private theorem e_mul_pi_bound : e*(16*Real.pi)≤1/64 := by
  have hh := (le_div_iff₀ (mul_pos (by norm_num : (0:ℝ)<1024) Real.pi_pos)).mp e_le_pi_bound
  nlinarith

private theorem xi_hasDerivAt {C : ℝ→Plane} {t dx dy : ℝ}
    (hx : HasDerivAt (fun s => C s 0) dx t)
    (hy : HasDerivAt (fun s => C s 1) dy t) :
    HasDerivAt (fun s => xi (C s)) (dx-e*(C t 1/sigma (C t 1))*dy) t := by
  convert hx.sub (((sigma_hasDerivAt (C t 1)).comp t hy).const_mul e) using 1
  · rfl
  · ring

private def kSlope (t : ℝ) : ℝ :=
  4*Real.pi*tauSlope (4*t-2)*Real.sin (Real.pi*tau (4*t-2))

private theorem kSlope_nonneg (t : ℝ) : 0≤kSlope t := by
  have hs := Real.sin_nonneg_of_nonneg_of_le_pi
    (mul_nonneg Real.pi_pos.le (Real.smoothTransition.nonneg (4*t-2)))
    (by nlinarith [Real.pi_pos,Real.smoothTransition.le_one (4*t-2)] :
      Real.pi*tau (4*t-2)≤Real.pi)
  exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) Real.pi_pos.le)
    (tauSlope_nonneg _)) hs

private theorem kSlope_le (t : ℝ) : kSlope t≤16*Real.pi := by
  have hs0 := Real.sin_nonneg_of_nonneg_of_le_pi
    (mul_nonneg Real.pi_pos.le (Real.smoothTransition.nonneg (4*t-2)))
    (by nlinarith [Real.pi_pos,Real.smoothTransition.le_one (4*t-2)] :
      Real.pi*tau (4*t-2)≤Real.pi)
  have hs1 := Real.sin_le_one (Real.pi*tau (4*t-2))
  have hp0 : 0≤4*Real.pi*tauSlope (4*t-2) :=
    mul_nonneg (mul_nonneg (by norm_num) Real.pi_pos.le) (tauSlope_nonneg _)
  have hp1 : 4*Real.pi*tauSlope (4*t-2)≤16*Real.pi := by
    nlinarith [Real.pi_pos,tauSlope_le_four (4*t-2)]
  exact (mul_le_mul_of_nonneg_left hs1 hp0).trans (by simpa using hp1)

private theorem Kstrip_x_hasDerivAt (t : ℝ) :
    HasDerivAt (fun s => Kstrip s 0) (2:ℝ) t := by
  convert ((hasDerivAt_id t).const_mul 2).const_add (-4) using 1
  · funext s; simp [Kstrip]
  · norm_num

private theorem Kstrip_y_hasDerivAt (t : ℝ) :
    HasDerivAt (fun s => Kstrip s 1) (kSlope t) t := by
  have hh := ((tau_hasDerivAt (4*t-2)).comp t
    (((hasDerivAt_id t).const_mul 4).sub_const 2)).const_mul Real.pi
  convert hh.cos.neg using 1
  · rfl
  · simp only [Function.comp_apply,id_eq]
    unfold kSlope; ring

private theorem xi_Kstrip_hasDerivAt (t : ℝ) :
    HasDerivAt (fun s => xi (Kstrip s)) (2-e*(Kstrip t 1/sigma (Kstrip t 1))*kSlope t) t :=
  xi_hasDerivAt (Kstrip_x_hasDerivAt t) (Kstrip_y_hasDerivAt t)

private theorem xi_Kstrip_deriv_pos (t : ℝ) :
    0<deriv (fun s => xi (Kstrip s)) t := by
  have hq := (abs_le.mp (sigma_quotient_abs_le (Kstrip t 1))).2
  have hmul := mul_le_mul_of_nonneg_right hq (kSlope_nonneg t)
  have hmul1 : (Kstrip t 1/sigma (Kstrip t 1))*kSlope t≤kSlope t := by simpa only [one_mul] using hmul
  have he := mul_le_mul_of_nonneg_left (hmul1.trans (kSlope_le t)) e_pos.le
  rw [(xi_Kstrip_hasDerivAt t).deriv]
  nlinarith [e_mul_pi_bound]

private def uParameter (t : ℝ) : ℝ := (t-1)/2
private def uSlopeX (t : ℝ) : ℝ :=
  2*(1-tau (uParameter t))+2*(1-uParameter t)*tauSlope (uParameter t)
private def uSlopeY (t : ℝ) : ℝ :=
  -2*tau (uParameter t)+2*(1-uParameter t)*tauSlope (uParameter t)

private theorem Ustrip_coordinates (t : ℝ) :
    Ustrip t= ![-2+2*(t-1)+4*(1-uParameter t)*tau (uParameter t),
      1+4*(1-uParameter t)*tau (uParameter t)] := by
  ext i
  fin_cases i <;> simp [Ustrip,TwoBoxProjection.project,TwoBoxTangleClosure.upperConnection,
    TwoBoxTangleClosure.terminalBend,uParameter,tau] <;> ring

private theorem Ustrip_x_hasDerivAt (t : ℝ) :
    HasDerivAt (fun s => Ustrip s 0) (uSlopeX t) t := by
  have hr : HasDerivAt uParameter (1/2:ℝ) t := ((hasDerivAt_id t).sub_const 1).div_const 2
  have ht := (tau_hasDerivAt (uParameter t)).comp t hr
  have hb := ((hasDerivAt_const t (1:ℝ)).sub hr).mul ht
  have hh := (((hasDerivAt_id t).sub_const 1).const_mul 2).const_add (-2)
  convert hh.add (hb.const_mul 4) using 1
  · funext s
    simpa [mul_assoc] using congrFun (Ustrip_coordinates s) 0
  · simp only [Pi.sub_apply,Function.comp_apply]
    unfold uSlopeX; ring

private theorem Ustrip_y_hasDerivAt (t : ℝ) :
    HasDerivAt (fun s => Ustrip s 1) (uSlopeY t) t := by
  have hr : HasDerivAt uParameter (1/2:ℝ) t := ((hasDerivAt_id t).sub_const 1).div_const 2
  have ht := (tau_hasDerivAt (uParameter t)).comp t hr
  have hb := ((hasDerivAt_const t (1:ℝ)).sub hr).mul ht
  convert (hasDerivAt_const t (1:ℝ)).add (hb.const_mul 4) using 1
  · funext s
    simpa [mul_assoc] using congrFun (Ustrip_coordinates s) 1
  · simp only [Pi.sub_apply,Function.comp_apply]
    unfold uSlopeY; ring

private theorem uSlopeX_nonneg {t : ℝ} (ht : t∈Icc (1:ℝ) 3) : 0≤uSlopeX t := by
  have hp : uParameter t≤1 := by dsimp [uParameter]; linarith [ht.2]
  have hτ := Real.smoothTransition.le_one (uParameter t)
  unfold uSlopeX
  exact add_nonneg (mul_nonneg (by norm_num) (by linarith))
    (mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (tauSlope_nonneg _))

private theorem uSlope_difference (t : ℝ) : uSlopeX t-uSlopeY t=2 := by
  unfold uSlopeX uSlopeY
  ring

private theorem Ustrip_y_ge_one {t : ℝ} (ht : t∈Icc (1:ℝ) 3) : 1≤Ustrip t 1 := by
  rw [Ustrip_coordinates]
  have hp : uParameter t≤1 := by dsimp [uParameter]; linarith [ht.2]
  change 1≤1+4*(1-uParameter t)*tau (uParameter t)
  have hh := mul_nonneg (show 0≤1-uParameter t by linarith)
    (Real.smoothTransition.nonneg (uParameter t))
  nlinarith

private theorem xi_Ustrip_hasDerivAt (t : ℝ) : HasDerivAt (fun s => xi (Ustrip s))
    (uSlopeX t-e*(Ustrip t 1/sigma (Ustrip t 1))*uSlopeY t) t :=
  xi_hasDerivAt (Ustrip_x_hasDerivAt t) (Ustrip_y_hasDerivAt t)

private theorem xi_Ustrip_deriv_pos {t : ℝ} (ht : t∈Icc (1:ℝ) 3) :
    0<deriv (fun s => xi (Ustrip s)) t := by
  have hy : 0<Ustrip t 1 := by linarith [Ustrip_y_ge_one ht]
  have hq : 0<Ustrip t 1/sigma (Ustrip t 1) := div_pos hy (sigma_pos _)
  have hq1 := (abs_le.mp (sigma_quotient_abs_le (Ustrip t 1))).2
  have heq := mul_le_mul_of_nonneg_left hq1 e_pos.le
  have hc : 0≤1-e*(Ustrip t 1/sigma (Ustrip t 1)) := by linarith [e_le_one_thousandth]
  have hp := mul_nonneg hc (uSlopeX_nonneg ht)
  have hstrict := mul_pos (mul_pos (by norm_num : (0:ℝ)<2) e_pos) hq
  rw [(xi_Ustrip_hasDerivAt t).deriv]
  have hd := uSlope_difference t
  nlinarith [mul_nonneg e_pos.le hq.le]

private theorem xTpos_hasDerivAt (y : ℝ) : HasDerivAt xTpos
    (-2*Real.pi*tauSlope (2*y)*Real.sin (Real.pi*tau (2*y))) y := by
  have hh := ((tau_hasDerivAt (2*y)).comp y ((hasDerivAt_id y).const_mul 2)).const_mul Real.pi
  convert (hasDerivAt_const y (3:ℝ)).add hh.cos using 1
  · rfl
  · simp only [Function.comp_apply]
    ring

private def lSlopeX (t : ℝ) : ℝ :=
  4*Real.pi*tauSlope (2*(7-2*t))*Real.sin (Real.pi*tau (2*(7-2*t)))

private theorem lSlopeX_nonneg (t : ℝ) : 0≤lSlopeX t := by
  have hs := Real.sin_nonneg_of_nonneg_of_le_pi
    (mul_nonneg Real.pi_pos.le (Real.smoothTransition.nonneg (2*(7-2*t))))
    (by nlinarith [Real.pi_pos,Real.smoothTransition.le_one (2*(7-2*t))] :
      Real.pi*tau (2*(7-2*t))≤Real.pi)
  exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) Real.pi_pos.le)
    (tauSlope_nonneg _)) hs

private theorem Lstrip_x_hasDerivAt (t : ℝ) : HasDerivAt (fun s => Lstrip s 0) (lSlopeX t) t := by
  have hh := (xTpos_hasDerivAt (7-2*t)).comp t
    ((hasDerivAt_const t (7:ℝ)).sub ((hasDerivAt_id t).const_mul 2))
  convert hh using 1
  · rfl
  · unfold lSlopeX; ring

private theorem Lstrip_y_hasDerivAt (t : ℝ) : HasDerivAt (fun s => Lstrip s 1) (-2:ℝ) t := by
  convert (hasDerivAt_const t (7:ℝ)).sub ((hasDerivAt_id t).const_mul 2) using 1
  · rfl
  · norm_num

private theorem xi_Lstrip_deriv_pos {t : ℝ} (ht : t∈Icc (3:ℝ) (69/20)) :
    0<deriv (fun s => xi (Lstrip s)) t := by
  have hy : 0<Lstrip t 1 := by change 0<7-2*t; linarith [ht.2]
  have hq := div_pos hy (sigma_pos (Lstrip t 1))
  have hh := xi_hasDerivAt (Lstrip_x_hasDerivAt t) (Lstrip_y_hasDerivAt t)
  rw [hh.deriv]
  nlinarith [lSlopeX_nonneg t,mul_pos e_pos hq]

private theorem rawXi_deriv_pos {t : ℝ} (ht : t∈Icc (11/20:ℝ) (69/20)) : 0<deriv rawXi t := by
  by_cases hK : t≤1
  · have htk : t∈Icc (1/2:ℝ) 1 := ⟨by linarith [ht.1],hK⟩
    have heq : EqOn rawXi (fun s => xi (Kstrip s)) (Icc (1/2:ℝ) 1) :=
      fun s hs => congrArg xi (p_K_positiveHalf hs)
    rw [deriv_eq_of_eqOn_closed (by norm_num : (1/2:ℝ)<1) rawXi_smooth
      (xi_smooth.comp Kstrip_smooth) heq htk]
    exact xi_Kstrip_deriv_pos t
  by_cases hU : t≤3
  · have htu : t∈Icc (1:ℝ) 3 := ⟨by linarith,hU⟩
    have heq : EqOn rawXi (fun s => xi (Ustrip s)) (Icc (1:ℝ) 3) :=
      fun s hs => congrArg xi (p_U hs)
    rw [deriv_eq_of_eqOn_closed (by norm_num : (1:ℝ)<3) rawXi_smooth
      (xi_smooth.comp Ustrip_smooth) heq htu]
    exact xi_Ustrip_deriv_pos htu
  have htl : t∈Icc (3:ℝ) (69/20) := ⟨by linarith,ht.2⟩
  have heq : EqOn rawXi (fun s => xi (Lstrip s)) (Icc (3:ℝ) (69/20)) := by
    intro s hs
    have hp := p_Lupper_even (t:=s) ⟨hs.1,by linarith [hs.2]⟩
    rw [xTeven_eq_pos (show 0≤7-2*s by linarith [hs.2])] at hp
    exact congrArg xi hp
  rw [deriv_eq_of_eqOn_closed (by norm_num : (3:ℝ)<69/20) rawXi_smooth
    (xi_smooth.comp Lstrip_smooth) heq htl]
  exact xi_Lstrip_deriv_pos htl

private theorem qLocal_hasDerivAt (s : ℝ) :
    HasDerivAt qLocal (deriv rawXi (fT s)*density 0 s) s := by
  have hr := (rawXi_smooth.differentiable (by simp) (fT s)).hasDerivAt
  convert (hr.comp s (clock_hasDerivAt 0 s)).sub_const b using 1
  rfl

private theorem qLocal_deriv_pos {s : ℝ} (hs : s∈Icc (-12:ℝ) 12) : 0<deriv qLocal s := by
  rw [(qLocal_hasDerivAt s).deriv]
  exact mul_pos (rawXi_deriv_pos (T_padded_clock_bounds hs)) (density_pos 0 s)

private def qCutoff (s : ℝ) : ℝ := tau (s+12)*tau (12-s)

private theorem qCutoff_smooth : ContDiff ℝ ∞ qCutoff := by unfold qCutoff tau; fun_prop
private theorem qCutoff_nonneg (s : ℝ) : 0≤qCutoff s :=
  mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)

private theorem qCutoff_le_one (s : ℝ) : qCutoff s≤1 :=
  (mul_le_mul_of_nonneg_right (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _)).trans
    (by simpa using Real.smoothTransition.le_one (12-s))

private theorem qCutoff_one {s : ℝ} (hs : s∈Icc (-11:ℝ) 11) : qCutoff s=1 := by
  rw [qCutoff,tau_one_of_one_le (by linarith [hs.1]),
    tau_one_of_one_le (by linarith [hs.2])]
  norm_num

private theorem qCutoff_zero_left {s : ℝ} (hs : s≤-12) : qCutoff s=0 := by
  rw [qCutoff,tau_zero_of_nonpos (by linarith)]
  simp

private theorem qCutoff_zero_right {s : ℝ} (hs : 12≤s) : qCutoff s=0 := by
  rw [qCutoff,tau_zero_of_nonpos (show 12-s≤0 by linarith)]
  simp

private def qDensity (s : ℝ) : ℝ := qCutoff s*deriv qLocal s+(1-qCutoff s)

private theorem qDensity_smooth : ContDiff ℝ ∞ qDensity := by
  have hd : ContDiff ℝ ∞ (deriv qLocal) := (contDiff_infty_iff_deriv.mp qLocal_smooth).2
  exact (qCutoff_smooth.mul hd).add (contDiff_const.sub qCutoff_smooth)

private theorem qDensity_one_left {s : ℝ} (hs : s≤-12) : qDensity s=1 := by
  simp [qDensity,qCutoff_zero_left hs]

private theorem qDensity_one_right {s : ℝ} (hs : 12≤s) : qDensity s=1 := by
  simp [qDensity,qCutoff_zero_right hs]

private theorem qDensity_pos (s : ℝ) : 0<qDensity s := by
  by_cases hL : s≤-12
  · rw [qDensity_one_left hL]; norm_num
  by_cases hR : 12≤s
  · rw [qDensity_one_right hR]; norm_num
  have hD := qLocal_deriv_pos (s:=s) ⟨by linarith,by linarith⟩
  have h0 := qCutoff_nonneg s
  have h1 := qCutoff_le_one s
  unfold qDensity
  by_cases hc : qCutoff s=1
  · rw [hc]; simpa using hD
  have ht : 0<1-qCutoff s := sub_pos.mpr (lt_of_le_of_ne h1 hc)
  exact add_pos_of_nonneg_of_pos (mul_nonneg h0 hD.le) ht

private theorem qDensity_compact : HasCompactSupport (fun s => qDensity s-1) := by
  change IsCompact (tsupport (fun s => qDensity s-1))
  apply (isCompact_Icc : IsCompact (Icc (-12:ℝ) 12)).of_isClosed_subset (isClosed_tsupport _)
  apply closure_minimal _ isClosed_Icc
  intro s hs
  constructor
  · by_contra h
    exact hs (by change qDensity s-1=0; rw [qDensity_one_left (le_of_not_ge h)]; ring)
  · by_contra h
    exact hs (by change qDensity s-1=0; rw [qDensity_one_right (le_of_not_ge h)]; ring)

private def qDiffeomorph : ℝ ≃ₘ[ℝ] ℝ :=
  RegularArcClock.speedClockDiffeomorph qDensity qDensity_smooth qDensity_pos qDensity_compact 0
private def q : ℝ→ℝ := RegularArcClock.speedClock qDensity 0

private theorem qDiffeomorph_apply (s : ℝ) : qDiffeomorph s=q s := rfl
private theorem q_smooth : ContDiff ℝ ∞ q := RegularArcClock.speedClock_smooth _ qDensity_smooth 0
private theorem q_hasDerivAt (s : ℝ) : HasDerivAt q (qDensity s) s :=
  RegularArcClock.speedClock_hasDerivAt _ qDensity_smooth.continuous 0 s
private theorem q_deriv_pos (s : ℝ) : 0<deriv q s := by rw [(q_hasDerivAt s).deriv]; exact qDensity_pos s
private theorem q_strictMono : StrictMono q := strictMono_of_hasDerivAt_pos q_hasDerivAt qDensity_pos
private theorem q_zero : q 0=0 := by simp [q]

private theorem q_eq_local {s : ℝ} (hs : s∈Icc (-11:ℝ) 11) : q s=qLocal s := by
  have heq : (∫ u in (0:ℝ)..s,qDensity u)=(∫ u in (0:ℝ)..s,deriv qLocal u) := by
    apply intervalIntegral.integral_congr
    intro u hu
    have hlo : -11≤min (0:ℝ) s := le_min (by norm_num) hs.1
    have hup : max (0:ℝ) s≤11 := max_le (by norm_num) hs.2
    have huc : u∈Icc (-11:ℝ) 11 := ⟨hlo.trans hu.1,hu.2.trans hup⟩
    simp [qDensity,qCutoff_one huc]
  have hd : ContDiff ℝ ∞ (deriv qLocal) := (contDiff_infty_iff_deriv.mp qLocal_smooth).2
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u _ => (qLocal_smooth.differentiable (by simp) u).hasDerivAt)
    (hd.continuous.intervalIntegrable 0 s)
  change (∫ u in (0:ℝ)..s,qDensity u)=qLocal s
  rw [heq,hint,qLocal_zero,sub_zero]

private theorem q_tail_slope {s : ℝ} (hs : 12≤|s|) : deriv q s=1 := by
  rw [(q_hasDerivAt s).deriv]
  rcases le_abs.mp hs with h|h
  · exact qDensity_one_right h
  · exact qDensity_one_left (by linarith)

private theorem q_T_coordinates {s : ℝ} (hs : s∈Icc (-11:ℝ) 11) :
    q s=T s 0-e*sigma (T s 1)-b := q_eq_local hs

private def qInverse : ℝ→ℝ := qDiffeomorph.symm

private theorem qInverse_smooth : ContDiff ℝ ∞ qInverse := qDiffeomorph.symm.contMDiff.contDiff
private theorem qInverse_q (s : ℝ) : qInverse (q s)=s := qDiffeomorph.symm_apply_apply s
private theorem q_qInverse (s : ℝ) : q (qInverse s)=s := qDiffeomorph.apply_symm_apply s
private theorem qInverse_zero : qInverse 0=0 := by
  simpa only [q_zero] using qInverse_q 0

private def Nq (x : Plane) : Plane := ![q (x 0)+q (-x 1),q (x 0)-q (-x 1)]
private def NqInverse (x : Plane) : Plane :=
  ![qInverse ((x 0+x 1)/2),-qInverse ((x 0-x 1)/2)]

private theorem Nq_smooth : ContDiff ℝ ∞ Nq := by
  apply contDiff_pi.mpr
  intro i
  fin_cases i
  · exact (q_smooth.comp (contDiff_apply ℝ ℝ 0)).add
      (q_smooth.comp (contDiff_apply ℝ ℝ 1).neg)
  · exact (q_smooth.comp (contDiff_apply ℝ ℝ 0)).sub
      (q_smooth.comp (contDiff_apply ℝ ℝ 1).neg)

private theorem NqInverse_smooth : ContDiff ℝ ∞ NqInverse := by
  apply contDiff_pi.mpr
  intro i
  fin_cases i
  · exact qInverse_smooth.comp (((contDiff_apply ℝ ℝ 0).add (contDiff_apply ℝ ℝ 1)).div_const 2)
  · exact (qInverse_smooth.comp (((contDiff_apply ℝ ℝ 0).sub (contDiff_apply ℝ ℝ 1)).div_const 2)).neg

private theorem NqInverse_Nq (x : Plane) : NqInverse (Nq x)=x := by
  ext i
  fin_cases i
  · change qInverse ((q (x 0)+q (-x 1)+(q (x 0)-q (-x 1)))/2)=x 0
    rw [show (q (x 0)+q (-x 1)+(q (x 0)-q (-x 1)))/2=q (x 0) by ring,qInverse_q]
  · change -qInverse ((q (x 0)+q (-x 1)-(q (x 0)-q (-x 1)))/2)=x 1
    rw [show (q (x 0)+q (-x 1)-(q (x 0)-q (-x 1)))/2=q (-x 1) by ring,qInverse_q,neg_neg]

private theorem Nq_NqInverse (x : Plane) : Nq (NqInverse x)=x := by
  ext i
  fin_cases i
  · change q (qInverse ((x 0+x 1)/2))+q (-(-qInverse ((x 0-x 1)/2)))=x 0
    rw [neg_neg,q_qInverse,q_qInverse]
    ring
  · change q (qInverse ((x 0+x 1)/2))-q (-(-qInverse ((x 0-x 1)/2)))=x 1
    rw [neg_neg,q_qInverse,q_qInverse]
    ring

private def NqDiffeomorph : Plane ≃ₘ⟮𝓘(ℝ,Plane),𝓘(ℝ,Plane)⟯ Plane where
  toFun := Nq
  invFun := NqInverse
  left_inv := NqInverse_Nq
  right_inv := Nq_NqInverse
  contMDiff_toFun := Nq_smooth.contMDiff
  contMDiff_invFun := NqInverse_smooth.contMDiff

private theorem Nq_horizontal (s : ℝ) : Nq ![s,0]=![q s,q s] := by simp [Nq,q_zero]
private theorem Nq_vertical (s : ℝ) : Nq ![0,s]=![q (-s),-q (-s)] := by simp [Nq,q_zero]

private def inverseRadiusSquared (x : Plane) : ℝ :=
  (qInverse ((x 0+x 1)/2))^2+(qInverse ((x 0-x 1)/2))^2

private theorem Nq_modelDisk (x : Plane) : x∈Nq '' modelDisk ↔ inverseRadiusSquared x<25 := by
  constructor
  · rintro ⟨y,hy,rfl⟩
    have hi := NqInverse_Nq y
    have h0 := congrFun hi 0
    have h1 := congrFun hi 1
    change qInverse (((Nq y) 0+(Nq y) 1)/2)=y 0 at h0
    change -qInverse (((Nq y) 0-(Nq y) 1)/2)=y 1 at h1
    unfold inverseRadiusSquared
    rw [h0,show qInverse (((Nq y) 0-(Nq y) 1)/2)=-(y 1) by linarith [h1]]
    simpa only [modelDisk,Set.mem_ofPred_eq,neg_sq] using hy
  · intro h
    refine ⟨NqInverse x,?_,Nq_NqInverse x⟩
    change (NqInverse x 0)^2+(NqInverse x 1)^2<25
    simpa [NqInverse,inverseRadiusSquared] using h

private def hTotal (ξ : ℝ) : ℝ := T (qInverse (ξ-b)) 1
private def k0 (ξ : ℝ) : ℝ := hadamardFactor hTotal b ξ (1:ℝ)

private theorem hTotal_smooth : ContDiff ℝ ∞ hTotal :=
  ((contDiff_apply ℝ ℝ 1).comp T_smooth).comp
    (qInverse_smooth.comp (contDiff_id.sub contDiff_const))

private theorem hTotal_b : hTotal b=0 := by
  simp [hTotal,qInverse_zero,T_zero]

private theorem k0_smooth : ContDiff ℝ ∞ k0 :=
  (ContDiff.contDiff_hadamardFactor hTotal hTotal_smooth b).clm_apply contDiff_const

private theorem k0_factor (ξ : ℝ) : hTotal ξ=(ξ-b)*k0 ξ := by
  have hh := ContDiff.sub_eq_hadamardFactor_apply hTotal (hTotal_smooth.of_le (by norm_num)) b ξ
  rw [hTotal_b,sub_zero] at hh
  calc
    hTotal ξ = hadamardFactor hTotal b ξ (ξ-b) := hh
    _ = hadamardFactor hTotal b ξ ((ξ-b) • (1:ℝ)) := by simp [smul_eq_mul]
    _ = (ξ-b) • hadamardFactor hTotal b ξ (1:ℝ) := by rw [map_smul]
    _ = _ := rfl

private theorem k0_eq_quotient {ξ : ℝ} (hξ : ξ≠b) : k0 ξ=hTotal ξ/(ξ-b) := by
  apply (eq_div_iff (sub_ne_zero.mpr hξ)).mpr
  rw [k0_factor]
  ring

private theorem hTotal_actual_T {s : ℝ} (hs : s∈Icc (-11:ℝ) 11) :
    hTotal (T s 0-e*sigma (T s 1))=T s 1 := by
  unfold hTotal
  rw [show T s 0-e*sigma (T s 1)-b=q s by exact (q_T_coordinates hs).symm,qInverse_q]

private def tailWidth (M : ℝ) : ℝ := 1+72*|M|
private def tailBump (M L r : ℝ) : ℝ :=
  (1/tailWidth M)*bump 0 1 ((r-L)/tailWidth M)
private def tailCorrection (M L r : ℝ) : ℝ := M*tailBump M L r

private theorem tailWidth_pos (M : ℝ) : 0<tailWidth M := by dsimp [tailWidth]; positivity
private theorem tailWidth_large (M : ℝ) : 36*|M|<tailWidth M := by
  dsimp [tailWidth]
  nlinarith [abs_nonneg M]

private theorem tailBump_smooth (M L : ℝ) : ContDiff ℝ ∞ (tailBump M L) := by
  exact contDiff_const.mul ((bump_smooth 0 1).comp ((contDiff_id.sub contDiff_const).div_const _))

private theorem tailBump_nonneg (M L r : ℝ) : 0≤tailBump M L r :=
  mul_nonneg (div_nonneg (by norm_num) (tailWidth_pos M).le)
    (bump_nonneg (by norm_num : (0:ℝ)<1) _)

private theorem tailBump_le (M L r : ℝ) : tailBump M L r≤18/tailWidth M := by
  have hh := mul_le_mul_of_nonneg_left (bump_unit_le_eighteen ((r-L)/tailWidth M))
    (show 0≤1/tailWidth M from div_nonneg (by norm_num) (tailWidth_pos M).le)
  simpa [tailBump,div_eq_mul_inv,mul_comm] using hh

private theorem tailBump_zero_left (M L : ℝ) {r : ℝ} (hr : r≤L) : tailBump M L r=0 := by
  have harg : (r-L)/tailWidth M≤0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (tailWidth_pos M).le
  rw [tailBump,bump_zero_left 0 1 harg,mul_zero]

private theorem tailBump_zero_right (M L : ℝ) {r : ℝ} (hr : L+tailWidth M≤r) : tailBump M L r=0 := by
  have harg : 1≤(r-L)/tailWidth M := (le_div_iff₀ (tailWidth_pos M)).mpr (by linarith)
  rw [tailBump,bump_zero_right 0 1 harg,mul_zero]

private theorem tailCorrection_smooth (M L : ℝ) : ContDiff ℝ ∞ (tailCorrection M L) :=
  contDiff_const.mul (tailBump_smooth M L)

private theorem tailCorrection_compact (M L : ℝ) : HasCompactSupport (tailCorrection M L) := by
  change IsCompact (tsupport (tailCorrection M L))
  apply (isCompact_Icc : IsCompact (Icc L (L+tailWidth M))).of_isClosed_subset (isClosed_tsupport _)
  apply closure_minimal _ isClosed_Icc
  intro r hr
  constructor
  · by_contra h
    exact hr (by simp [tailCorrection,tailBump_zero_left M L (le_of_not_ge h)])
  · by_contra h
    exact hr (by simp [tailCorrection,tailBump_zero_right M L (le_of_not_ge h)])

private theorem tailCorrection_density_bound (M L r : ℝ) : 3/4≤1+tailCorrection M L r := by
  have hB0 := tailBump_nonneg M L r
  have hB1 := tailBump_le M L r
  have hscale : |M| *(18/tailWidth M)≤1/4 := by
    rw [←mul_div_assoc]
    apply (div_le_iff₀ (tailWidth_pos M)).mpr
    dsimp [tailWidth]
    nlinarith [abs_nonneg M]
  have ha := mul_le_mul_of_nonneg_left hB1 (abs_nonneg M)
  have hn := mul_le_mul_of_nonneg_right (neg_le_abs M) hB0
  unfold tailCorrection
  nlinarith

private theorem tailBump_integral (M L : ℝ) :
    (∫ r in L..L+tailWidth M,tailBump M L r)=1 := by
  have hW := tailWidth_pos M
  have harg : (fun r : ℝ => bump 0 1 ((r-L)/tailWidth M))=
      (fun r : ℝ => bump 0 1 ((1/tailWidth M)*r+(-L/tailWidth M))) := by
    funext r
    congr 1
    ring
  unfold tailBump
  rw [intervalIntegral.integral_const_mul,harg,
    intervalIntegral.integral_comp_mul_add _ (show (1/tailWidth M)≠0 by positivity)]
  have hL : (1/tailWidth M)*L+(-L/tailWidth M)=0 := by ring
  have hR : (1/tailWidth M)*(L+tailWidth M)+(-L/tailWidth M)=1 := by field_simp [hW.ne']; ring
  rw [hL,hR,bump_integral (by norm_num : (0:ℝ)<1)]
  simp [smul_eq_mul,hW.ne']

private theorem tailCorrection_integral (M L : ℝ) :
    (∫ r in L..L+tailWidth M,tailCorrection M L r)=M := by
  rw [show tailCorrection M L=(fun r => M*tailBump M L r) by rfl,
    intervalIntegral.integral_const_mul,tailBump_integral,mul_one]

private theorem clock_quarter (i : Fin 2) :
    clock i (1/4)=clockOffset i+clockEpsilon*(1/4)+densityCoefficient i := by
  rw [clock,clock_integral_formula,bump_integral (by norm_num : (0:ℝ)<1/4),
    bump_integral_before 1 2 0 (1/4) (by norm_num) (by norm_num)]
  ring

private theorem fT_quarter : fT (1/4:ℝ)=27/8 := by
  rw [fT,clock_quarter]
  norm_num [clockOffset,clockEpsilon,densityCoefficient]

private theorem fM_quarter : fM (1/4:ℝ)=141/8 := by
  rw [fM,clock_quarter]
  norm_num [clockOffset,clockEpsilon,densityCoefficient]

private theorem tauSlope_half : tauSlope (1/2:ℝ)=2 := by
  norm_num [tauSlope,tau_half]

private theorem xTpos_quarter : xTpos (1/4:ℝ)=3 := by
  change 3+Real.cos (Real.pi*tau (2*(1/4:ℝ)))=3
  rw [show 2*(1/4:ℝ)=1/2 by norm_num,tau_half,show Real.pi*(1/2:ℝ)=Real.pi/2 by ring,Real.cos_pi_div_two]
  ring

private theorem xMpos_quarter : xMpos (1/4:ℝ)=3 := by
  change 3-Real.cos (Real.pi*tau (2*(1/4:ℝ)))=3
  rw [show 2*(1/4:ℝ)=1/2 by norm_num,tau_half,show Real.pi*(1/2:ℝ)=Real.pi/2 by ring,Real.cos_pi_div_two]
  ring

private theorem T_quarter : T (1/4:ℝ)=![3,1/4] := by
  rw [T,fT_quarter,p_Lupper_even (by norm_num : (27/8:ℝ)∈Icc 3 4)]
  norm_num
  rw [xTeven_eq_pos (by norm_num : (0:ℝ)≤1/4),xTpos_quarter]

private theorem q_quarter : q (1/4:ℝ)=23/4-e*(sigma (1/4)-1) := by
  rw [q_T_coordinates (by norm_num : (1/4:ℝ)∈Icc (-11) 11),T_quarter]
  simp [b]
  ring

private theorem q_quarter_gt : (57/10:ℝ)<q (1/4) := by
  have hσ : sigma (1/4:ℝ)<2 := by
    nlinarith [sigma_sq (1/4:ℝ),sigma_pos (1/4:ℝ)]
  have he := mul_le_mul_of_nonneg_left (show sigma (1/4:ℝ)-1≤1 by linarith) e_pos.le
  rw [q_quarter]
  nlinarith [e_le_one_thousandth]

private theorem q_positive_value_lower {s : ℝ} (hs : 1/4≤s) : (57/10:ℝ)<q s :=
  q_quarter_gt.trans_le (q_strictMono.monotone hs)

private theorem rawXi_deriv_K {t : ℝ} (ht : t∈Icc (1/2:ℝ) 1) :
    deriv rawXi t=2-e*(Kstrip t 1/sigma (Kstrip t 1))*kSlope t := by
  have heq : EqOn rawXi (fun s => xi (Kstrip s)) (Icc (1/2:ℝ) 1) :=
    fun s hs => congrArg xi (p_K_positiveHalf hs)
  rw [deriv_eq_of_eqOn_closed (by norm_num : (1/2:ℝ)<1) rawXi_smooth
    (xi_smooth.comp Kstrip_smooth) heq ht]
  change deriv (fun s => xi (Kstrip s)) t= _
  exact (xi_Kstrip_hasDerivAt t).deriv

private theorem rawXi_deriv_L {t : ℝ} (ht : t∈Icc (3:ℝ) (69/20)) :
    deriv rawXi t=lSlopeX t+2*e*(Lstrip t 1/sigma (Lstrip t 1)) := by
  have heq : EqOn rawXi (fun s => xi (Lstrip s)) (Icc (3:ℝ) (69/20)) := by
    intro s hs
    have hp := p_Lupper_even (t:=s) ⟨hs.1,by linarith [hs.2]⟩
    rw [xTeven_eq_pos (show 0≤7-2*s by linarith [hs.2])] at hp
    exact congrArg xi hp
  rw [deriv_eq_of_eqOn_closed (by norm_num : (3:ℝ)<69/20) rawXi_smooth
    (xi_smooth.comp Lstrip_smooth) heq ht]
  change deriv (fun s => xi (Lstrip s)) t= _
  rw [(xi_hasDerivAt (Lstrip_x_hasDerivAt t) (Lstrip_y_hasDerivAt t)).deriv]
  ring

private theorem lSlopeX_le (t : ℝ) : lSlopeX t≤16*Real.pi := by
  have he : lSlopeX t=kSlope (4-t) := by
    unfold lSlopeX kSlope
    rw [show 2*(7-2*t)=4*(4-t)-2 by ring]
  rw [he]
  exact kSlope_le _

private theorem q_deriv_eq_local {s : ℝ} (hs : s∈Icc (-11:ℝ) 11) : deriv q s=deriv qLocal s :=
  deriv_eq_of_eqOn_closed (by norm_num : (-11:ℝ)<11) q_smooth qLocal_smooth
    (fun _ ht => q_eq_local ht) hs

private theorem q_positive_deriv_upper {s : ℝ} (hs : s∈Icc (1/4:ℝ) 11) :
    deriv q s≤density 0 s*(16*Real.pi+2*e) := by
  have hlo := (clock_strictMono 0).monotone hs.1
  have hup := (clock_strictMono 0).monotone hs.2
  change fT (1/4)≤fT s at hlo
  rw [fT_quarter] at hlo
  rw [clock_right 0 (s:=11) (by norm_num)] at hup
  norm_num [clockOffset,clockEpsilon,densityCoefficient] at hup
  change fT s≤551/160 at hup
  have ht : fT s∈Icc (3:ℝ) (69/20) := ⟨by linarith,by linarith⟩
  have hq := (abs_le.mp (sigma_quotient_abs_le (Lstrip (fT s) 1))).2
  have he := mul_le_mul_of_nonneg_left hq (show 0≤2*e from mul_nonneg (by norm_num) e_pos.le)
  have hξ : deriv rawXi (fT s)≤16*Real.pi+2*e := by
    rw [rawXi_deriv_L ht]
    nlinarith [lSlopeX_le (fT s)]
  rw [q_deriv_eq_local ⟨by linarith [hs.1],hs.2⟩,(qLocal_hasDerivAt s).deriv]
  exact (mul_le_mul_of_nonneg_right hξ (density_pos 0 s).le).trans_eq (by ring)

private theorem density_positive_upper {s : ℝ} (hs : 1/4≤s) : density 0 s≤11/320 := by
  unfold density
  rw [bump_zero_right 0 (1/4) hs]
  have hb := bump_shift_le_eighteen s
  norm_num [clockEpsilon,densityCoefficient]
  linarith

private theorem q_positive_deriv_rational {s : ℝ} (hs : s∈Icc (1/4:ℝ) 11) :
    deriv q s≤352011/160000 := by
  have hd := q_positive_deriv_upper hs
  have hρ := density_positive_upper hs.1
  have hπ := Real.pi_lt_four
  have he := e_le_one_thousandth
  have hscale : 16*Real.pi+2*e≤32001/500 := by linarith
  have hh := mul_le_mul hρ hscale (show 0≤16*Real.pi+2*e from add_nonneg (mul_nonneg (by norm_num) Real.pi_pos.le)
      (mul_nonneg (by norm_num) e_pos.le))
    (by norm_num : (0:ℝ)≤11/320)
  norm_num at hh
  linarith

private theorem q_far_positive_deriv_rational {s : ℝ} (hs : s∈Icc (2:ℝ) 11) :
    deriv q s≤32001/80000 := by
  have hd := q_positive_deriv_upper ⟨by linarith [hs.1],hs.2⟩
  rw [density_right 0 hs.1] at hd
  norm_num [clockEpsilon] at hd
  nlinarith [Real.pi_lt_four,e_le_one_thousandth]

private def cneg : ℝ := 129/10240

private theorem T_negative_clock_bounds {s : ℝ} (hs : s∈Icc (-11:ℝ) 0) :
    fT s∈Icc (89/160:ℝ) (5/8) := by
  rw [fT,clock_left 0 hs.2]
  norm_num [clockOffset,clockEpsilon]
  constructor <;> linarith [hs.1,hs.2]

private theorem Kstrip_negative_y {t : ℝ} (ht : t∈Icc (1/2:ℝ) (5/8)) : Kstrip t 1≤0 := by
  have hτ := Real.smoothTransition.monotone (show 4*t-2≤(1/2:ℝ) by linarith [ht.2])
  change tau (4*t-2)≤tau (1/2) at hτ
  rw [tau_half] at hτ
  have hcos : 0≤Real.cos (Real.pi*tau (4*t-2)) := Real.cos_nonneg_of_mem_Icc
    ⟨by nlinarith [Real.pi_pos,Real.smoothTransition.nonneg (4*t-2)],
      by nlinarith [Real.pi_pos,hτ]⟩
  change -Real.cos (Real.pi*tau (4*t-2))≤0
  exact neg_nonpos.mpr hcos

private theorem q_negative_deriv_formula {s : ℝ} (hs : s∈Icc (-11:ℝ) 0) :
    deriv q s=(2-e*(Kstrip (fT s) 1/sigma (Kstrip (fT s) 1))*kSlope (fT s))*clockEpsilon := by
  have ht := T_negative_clock_bounds hs
  rw [q_deriv_eq_local ⟨hs.1,by linarith [hs.2]⟩,(qLocal_hasDerivAt s).deriv,
    rawXi_deriv_K ⟨by linarith [ht.1],by linarith [ht.2]⟩,density_left 0 hs.2]

private theorem q_negative_deriv_bounds {s : ℝ} (hs : s∈Icc (-11:ℝ) 0) :
    (1/80:ℝ)≤deriv q s ∧ deriv q s≤cneg := by
  have ht := T_negative_clock_bounds hs
  have hY := Kstrip_negative_y (t:=fT s) ⟨by linarith [ht.1],ht.2⟩
  have hRatio : Kstrip (fT s) 1/sigma (Kstrip (fT s) 1)≤0 :=
    div_nonpos_of_nonpos_of_nonneg hY (sigma_pos _).le
  have hRatioLo := (abs_le.mp (sigma_quotient_abs_le (Kstrip (fT s) 1))).1
  have hSlope := kSlope_nonneg (fT s)
  have hSlopeHi := kSlope_le (fT s)
  have hMinus := mul_nonpos_of_nonpos_of_nonneg hRatio hSlope
  have hMinusE := mul_nonpos_of_nonneg_of_nonpos e_pos.le hMinus
  have hLowerMul := mul_le_mul_of_nonneg_right hRatioLo hSlope
  have hLowerE := mul_le_mul_of_nonneg_left hLowerMul e_pos.le
  have hScale := mul_le_mul_of_nonneg_left hSlopeHi e_pos.le
  rw [q_negative_deriv_formula hs]
  dsimp [clockEpsilon,cneg]
  constructor <;> nlinarith [e_mul_pi_bound]

private theorem q_negative_value_bound {s : ℝ} (hs : s∈Icc (-11:ℝ) 0) :
    |q s|≤cneg*|s| := by
  have hq : q s≤0 := (q_strictMono.monotone hs.2).trans_eq q_zero
  have hh := (convex_Icc (-11:ℝ) 0).image_sub_le_mul_sub_of_deriv_le
    q_smooth.continuous.continuousOn (q_smooth.differentiable (by simp)).differentiableOn
    (fun t ht => (q_negative_deriv_bounds (interior_subset ht)).2)
    s hs 0 (by norm_num) hs.2
  rw [q_zero] at hh
  rw [abs_of_nonpos hq,abs_of_nonpos hs.2]
  linarith

private def theta (s : ℝ) : ℝ := (1/4)*cutoff s-s

private theorem theta_smooth : ContDiff ℝ ∞ theta :=
  (contDiff_const.mul cutoff_smooth).sub contDiff_id

private theorem theta_central {s : ℝ} (hs : |s|≤1) : theta s=1/4-s := by
  rw [theta,cutoff_one hs,mul_one]

private theorem theta_tails {s : ℝ} (hs : 3/2≤|s|) : theta s=-s := by
  rw [theta,cutoff_zero hs]
  ring

private theorem theta_negative_range {s : ℝ} (hs : s∈Icc (-11:ℝ) 0) :
    theta s∈Icc (1/4:ℝ) 11 := by
  have h0 := cutoff_nonneg s
  have h1 := cutoff_le_one s
  constructor
  · by_cases hnear : -1≤s
    · rw [theta_central (abs_le.mpr ⟨by linarith,by linarith [hs.2]⟩)]
      linarith [hs.2]
    · unfold theta
      nlinarith
  · by_cases htail : 3/2≤|s|
    · rw [theta_tails htail]
      linarith [hs.1]
    · have hsmall : |s|≤3/2 := le_of_not_ge htail
      have hneg : -(3/2:ℝ)≤s := by linarith [(abs_le.mp hsmall).1]
      unfold theta
      nlinarith

private theorem theta_positive_range {s : ℝ} (hs : s∈Icc (1/4:ℝ) 11) :
    theta s∈Icc (-11:ℝ) 0 := by
  have h0 := cutoff_nonneg s
  have h1 := cutoff_le_one s
  unfold theta
  constructor <;> nlinarith [hs.1,hs.2]

private def Ystar : ℝ := 31/80
private def xiT (y : ℝ) : ℝ := xTpos y-e*sigma y
private def mu (y : ℝ) : ℝ := xMeven y-e*sigma y
private def muPos (y : ℝ) : ℝ := xMpos y-e*sigma y

private theorem xiT_smooth : ContDiff ℝ ∞ xiT := xTpos_smooth.sub (contDiff_const.mul sigma_smooth)
private theorem mu_smooth : ContDiff ℝ ∞ mu := xMeven_smooth.sub (contDiff_const.mul sigma_smooth)
private theorem muPos_smooth : ContDiff ℝ ∞ muPos := xMpos_smooth.sub (contDiff_const.mul sigma_smooth)
private theorem mu_reflect (y : ℝ) : mu (-y)=mu y := by rw [mu,mu,xMeven_reflect,sigma_reflect]
private theorem mu_abs (y : ℝ) : mu |y|=mu y := by
  by_cases hy : 0≤y
  · rw [abs_of_nonneg hy]
  · rw [abs_of_neg (lt_of_not_ge hy),mu_reflect]

private theorem mu_eq_pos {y : ℝ} (hy : 0≤y) : mu y=muPos y := by
  unfold mu muPos
  rw [xMeven_eq_pos hy]

private theorem e_lt_alpha : e<alpha := by
  have he := e_le_guard 2
  change e≤(1/4)*(alpha/2) at he
  linarith [alpha_pos]

private theorem muPos_hasDerivAt (y : ℝ) : HasDerivAt muPos
    (deriv xMpos y-e*(y/sigma y)) y := by
  have hm := (xMpos_smooth.differentiable (by simp) y).hasDerivAt
  convert hm.sub ((sigma_hasDerivAt y).const_mul e) using 1
  rfl

private theorem mu_deriv_pos {y : ℝ} (hy : y∈Icc (1/4:ℝ) (2/5)) : 0<deriv mu y := by
  have heq : EqOn mu muPos (Icc (0:ℝ) (1/2)) := fun s hs => mu_eq_pos hs.1
  rw [deriv_eq_of_eqOn_closed (by norm_num : (0:ℝ)<1/2) mu_smooth muPos_smooth heq
    ⟨by linarith [hy.1],by linarith [hy.2]⟩,(muPos_hasDerivAt y).deriv]
  have hq := (abs_le.mp (sigma_quotient_abs_le y)).2
  have hm := mul_le_mul_of_nonneg_left hq e_pos.le
  linarith [alpha_le hy,e_lt_alpha]

private theorem mu_strictMonoOn : StrictMonoOn mu (Icc (1/4:ℝ) (2/5)) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _) mu_smooth.continuous.continuousOn
  exact fun y hy => mu_deriv_pos (interior_subset hy)

private theorem mu_central_upper {y : ℝ} (hy : y∈Icc (0:ℝ) (1/4)) : mu y≤3-e := by
  have hx := xMpos_strictMonoOn.monotoneOn ⟨hy.1,by linarith [hy.2]⟩
    (by norm_num : (1/4:ℝ)∈Icc 0 (1/2)) hy.2
  rw [xMpos_quarter] at hx
  have hσ := sigma_strictMonoOn.monotoneOn (show (0:ℝ)∈Ici 0 by simp) hy.1 hy.1
  rw [sigma_zero] at hσ
  have he := mul_le_mul_of_nonneg_left hσ e_pos.le
  rw [mu_eq_pos hy.1]
  unfold muPos
  linarith

private theorem xMpos_Ystar : xMpos Ystar=xTpos (9/80:ℝ) := by
  unfold xMpos xTpos Ystar
  norm_num
  rw [show (31/40:ℝ)=1-9/40 by norm_num,tau_reflect]
  rw [show Real.pi*(1-tau (9/40:ℝ))=Real.pi-Real.pi*tau (9/40:ℝ) by ring,Real.cos_pi_sub]
  ring

private theorem xTpos_nine_eighty_gt : (3:ℝ)+c0<xTpos (9/80) := by
  have hx := xTpos_strictAntiOn (by norm_num : (9/80:ℝ)∈Icc 0 (1/2))
    (by norm_num : (1/8:ℝ)∈Icc 0 (1/2)) (by norm_num)
  have he : xTpos (1/8:ℝ)=3+c0 := by norm_num [xTpos,c0]
  rw [he] at hx
  exact hx

private theorem sigma_Ystar_lt_two : sigma Ystar<2 := by
  have hσ := sigma_sq Ystar
  norm_num [Ystar] at hσ ⊢
  have hp : 0<sigma (31/80:ℝ) := sigma_pos _
  nlinarith

private theorem mu_Ystar_gt_central : 3-e<mu Ystar := by
  have hx := xTpos_nine_eighty_gt
  rw [←xMpos_Ystar] at hx
  have he := mul_le_mul_of_nonneg_left (show sigma Ystar-1≤1 by linarith [sigma_Ystar_lt_two]) e_pos.le
  rw [mu_eq_pos (by norm_num [Ystar])]
  unfold muPos
  nlinarith [c0_gt_half,e_le_one_thousandth]

private theorem mu_Ystar_lt_xiT : mu Ystar<xiT (9/80:ℝ) := by
  have hσ : sigma (9/80:ℝ)<sigma Ystar :=
    sigma_strictMonoOn (by norm_num) (by norm_num [Ystar]) (by norm_num [Ystar])
  rw [mu_eq_pos (by norm_num [Ystar])]
  unfold muPos xiT
  rw [xMpos_Ystar]
  nlinarith [mul_pos e_pos (sub_pos.mpr hσ)]

private theorem mu_upper {y : ℝ} (hy : |y|≤Ystar) : mu y≤mu Ystar := by
  rw [←mu_abs y]
  by_cases hc : |y|≤1/4
  · exact (mu_central_upper ⟨abs_nonneg y,hc⟩).trans mu_Ystar_gt_central.le
  · have hybound : |y|≤31/80 := by simpa only [Ystar] using hy
    exact mu_strictMonoOn.monotoneOn ⟨by linarith,by linarith⟩
      (by norm_num [Ystar] : Ystar∈Icc (1/4:ℝ) (2/5)) hy

private theorem xiT_half : xiT (1/2:ℝ)=2-e*sigma (1/2:ℝ) := by
  unfold xiT xTpos
  rw [show 2*(1/2:ℝ)=1 by norm_num,tau_one_of_one_le le_rfl,mul_one,Real.cos_pi]
  ring

private theorem mu_lower {y : ℝ} (hy : |y|≤Ystar) : xiT (1/2:ℝ)<mu y := by
  have hx : (2:ℝ)≤xMeven y := by unfold xMeven; linarith [Real.cos_le_one (Real.pi*(tau (2*y)+tau (-2*y)))]
  have hσ := sigma_strictMonoOn.monotoneOn (abs_nonneg y) (by norm_num [Ystar]) hy
  have heven : sigma |y|=sigma y := by
    by_cases hh : 0≤y
    · rw [abs_of_nonneg hh]
    · rw [abs_of_neg (lt_of_not_ge hh),sigma_reflect]
  rw [heven] at hσ
  have hσ' : sigma Ystar<sigma (1/2:ℝ) :=
    sigma_strictMonoOn (by norm_num [Ystar]) (by norm_num) (by norm_num [Ystar])
  rw [xiT_half]
  unfold mu
  nlinarith [mul_pos e_pos (sub_pos.mpr hσ')]

private theorem mu_between_physical_graph {y : ℝ} (hy : |y|≤Ystar) :
    xiT (1/2:ℝ)<mu y ∧ mu y<xiT (9/80:ℝ) :=
  ⟨mu_lower hy,(mu_upper hy).trans_lt mu_Ystar_lt_xiT⟩

private def graphStart : ℝ := (clockDiffeomorph 0).symm (13/4)
private def physicalH (y : ℝ) : ℝ := 7-2*fT (qInverse (mu y-b))

private theorem fT_inverse (t : ℝ) : fT ((clockDiffeomorph 0).symm t)=t := by
  rw [fT,←clockDiffeomorph_apply]
  exact (clockDiffeomorph 0).apply_symm_apply t

private theorem fT_minus_eleven : fT (-11:ℝ)=89/160 := by
  rw [fT,clock_left 0 (s:=-11) (by norm_num)]
  norm_num [clockOffset,clockEpsilon]

private theorem fT_eleven : fT (11:ℝ)=551/160 := by
  rw [fT,clock_right 0 (s:=11) (by norm_num)]
  norm_num [clockOffset,clockEpsilon,densityCoefficient]

private theorem graphStart_clock : fT graphStart=13/4 := fT_inverse _

private theorem graphStart_mem : graphStart∈Ioo (-11:ℝ) 11 := by
  have hl : fT (-11)<fT graphStart := by rw [fT_minus_eleven,graphStart_clock]; norm_num
  have hu : fT graphStart<fT 11 := by rw [graphStart_clock,fT_eleven]; norm_num
  exact ⟨(clock_strictMono 0).lt_iff_lt.mp hl,(clock_strictMono 0).lt_iff_lt.mp hu⟩

private theorem T_L_coordinates {s : ℝ} (hs : fT s∈Icc (3:ℝ) (7/2)) :
    T s=![xTpos (7-2*fT s),7-2*fT s] := by
  rw [T,p_Lupper_even ⟨hs.1,by linarith [hs.2]⟩]
  rw [xTeven_eq_pos (show 0≤7-2*fT s by linarith [hs.2])]

private theorem q_L_coordinates {s : ℝ} (hs : s∈Icc (-11:ℝ) 11)
    (ht : fT s∈Icc (3:ℝ) (7/2)) : q s=xiT (7-2*fT s)-b := by
  rw [q_T_coordinates hs,T_L_coordinates ht]
  rfl

private theorem q_graphStart : q graphStart=xiT (1/2:ℝ)-b := by
  rw [q_L_coordinates ⟨graphStart_mem.1.le,graphStart_mem.2.le⟩
    (by rw [graphStart_clock]; norm_num),graphStart_clock]
  norm_num

private theorem q_eleven_physical : q (11:ℝ)=xiT (9/80:ℝ)-b := by
  rw [q_L_coordinates (by norm_num : (11:ℝ)∈Icc (-11) 11)
    (by rw [fT_eleven]; norm_num),fT_eleven]
  norm_num

private theorem physicalH_source_range {y : ℝ} (hy : |y|≤Ystar) :
    qInverse (mu y-b)∈Ioo graphStart 11 := by
  have hmu := mu_between_physical_graph hy
  have hlo : q graphStart<q (qInverse (mu y-b)) := by
    rw [q_graphStart,q_qInverse]
    linarith [hmu.1]
  have hup : q (qInverse (mu y-b))<q 11 := by
    rw [q_eleven_physical,q_qInverse]
    linarith [hmu.2]
  exact ⟨q_strictMono.lt_iff_lt.mp hlo,q_strictMono.lt_iff_lt.mp hup⟩

private theorem physicalH_clock_range {y : ℝ} (hy : |y|≤Ystar) :
    fT (qInverse (mu y-b))∈Ioo (13/4:ℝ) (551/160) := by
  have hs := physicalH_source_range hy
  have hl := clock_strictMono 0 hs.1
  have hu := clock_strictMono 0 hs.2
  change fT graphStart<fT (qInverse (mu y-b)) at hl
  change fT (qInverse (mu y-b))<fT 11 at hu
  rw [graphStart_clock] at hl
  rw [fT_eleven] at hu
  exact ⟨hl,hu⟩

private theorem physicalH_smooth : ContDiff ℝ ∞ physicalH :=
  contDiff_const.sub (contDiff_const.mul ((clock_smooth 0).comp
    (qInverse_smooth.comp (mu_smooth.sub contDiff_const))))

private theorem physicalH_reflect (y : ℝ) : physicalH (-y)=physicalH y := by
  unfold physicalH
  rw [mu_reflect]

private theorem physicalH_between {y : ℝ} (hy : |y|≤Ystar) :
    (9/80:ℝ)<physicalH y ∧ physicalH y<1/2 := by
  have ht := physicalH_clock_range hy
  unfold physicalH
  constructor <;> linarith [ht.1,ht.2]

private theorem physicalH_actual_T {y : ℝ} (hy : |y|≤Ystar) :
    T (qInverse (mu y-b))=![xTpos (physicalH y),physicalH y] := by
  have ht := physicalH_clock_range hy
  exact T_L_coordinates ⟨by linarith [ht.1],by linarith [ht.2]⟩

private theorem physicalH_graph {y : ℝ} (hy : |y|≤Ystar) :
    hTotal (mu y)=physicalH y := by
  unfold hTotal
  rw [physicalH_actual_T hy]
  rfl

private theorem physicalH_inverse_spec {y : ℝ} (hy : |y|≤Ystar) :
    xiT (physicalH y)=mu y := by
  have hs := physicalH_source_range hy
  have ht := physicalH_clock_range hy
  have hq := q_L_coordinates
    (s:=qInverse (mu y-b)) ⟨graphStart_mem.1.le.trans hs.1.le,hs.2.le⟩
    ⟨by linarith [ht.1],by linarith [ht.2]⟩
  rw [q_qInverse] at hq
  change mu y-b=xiT (physicalH y)-b at hq
  linarith

private theorem M_actual_mu {s : ℝ} (hs : s∈Icc (-11:ℝ) 11) :
    xi (M s)=mu (M s 1) := by
  have hp := M_padded_coordinates hs
  rw [hp]
  rfl

private theorem M_padded_physicalH {s : ℝ} (hs : s∈Icc (-11:ℝ) 11) :
    (9/80:ℝ)<hTotal (xi (M s)) ∧ hTotal (xi (M s))<1/2 := by
  have hy : |M s 1|≤Ystar := M_padded_y_bounds hs
  rw [M_actual_mu hs,physicalH_graph hy]
  exact physicalH_between hy

private theorem fT_zero : fT 0=5/8 := by simp [fT,clock,clockOffset]

private theorem Kstrip_crossing_y : Kstrip (5/8:ℝ) 1=0 := by
  change -Real.cos (Real.pi*tau (4*(5/8:ℝ)-2))=0
  rw [show 4*(5/8:ℝ)-2=1/2 by norm_num,tau_half,
    show Real.pi*(1/2:ℝ)=Real.pi/2 by ring,Real.cos_pi_div_two]
  norm_num

private theorem kSlope_crossing : kSlope (5/8:ℝ)=8*Real.pi := by
  unfold kSlope
  rw [show 4*(5/8:ℝ)-2=1/2 by norm_num,tauSlope_half,tau_half,
    show Real.pi*(1/2:ℝ)=Real.pi/2 by ring,Real.sin_pi_div_two]
  ring

private theorem qLocal_deriv_zero : deriv qLocal 0=1/80 := by
  rw [(qLocal_hasDerivAt 0).deriv,fT_zero,
    rawXi_deriv_K (by norm_num : (5/8:ℝ)∈Icc (1/2) 1),Kstrip_crossing_y,
    density_left 0 (by norm_num)]
  norm_num [clockEpsilon]

private theorem q_deriv_zero : deriv q 0=1/80 := by
  rw [q_deriv_eq_local (by norm_num : (0:ℝ)∈Icc (-11) 11),qLocal_deriv_zero]

private theorem qDensity_zero : qDensity 0=1/80 := by
  have h := q_deriv_zero
  rw [(q_hasDerivAt 0).deriv] at h
  exact h

private theorem p_y_deriv_crossing : deriv (fun t => p t 1) (5/8:ℝ)=8*Real.pi := by
  have heq : EqOn (fun t => p t 1) (fun t => Kstrip t 1) (Icc (1/2:ℝ) 1) :=
    fun t ht => congrFun (p_K_positiveHalf ht) 1
  have hd : deriv (fun t => p t 1) (5/8:ℝ)=deriv (fun t => Kstrip t 1) (5/8:ℝ) :=
    deriv_eq_of_eqOn_closed (by norm_num : (1/2:ℝ)<1)
      ((contDiff_apply ℝ ℝ 1).comp p_smooth) ((contDiff_apply ℝ ℝ 1).comp Kstrip_smooth)
      heq (by norm_num)
  rw [hd,(Kstrip_y_hasDerivAt (5/8:ℝ)).deriv,kSlope_crossing]

private theorem T_y_hasDerivAt_zero : HasDerivAt (fun s => T s 1) (Real.pi/20) 0 := by
  have hp : HasDerivAt (fun t => p t 1) (8*Real.pi) (fT 0) := by
    rw [fT_zero]
    have h : HasDerivAt (fun t => p t 1) (deriv (fun t => p t 1) (5/8:ℝ)) (5/8:ℝ) :=
      (((contDiff_apply ℝ ℝ 1).comp p_smooth).differentiable (by simp) (5/8:ℝ)).hasDerivAt
    rw [p_y_deriv_crossing] at h
    exact h
  convert hp.comp 0 (clock_hasDerivAt 0 0) using 1
  · rfl
  · rw [density_left 0 (by norm_num)]
    norm_num [clockEpsilon]
    ring

private theorem qInverse_hasDerivAt_zero : HasDerivAt qInverse (80:ℝ) 0 := by
  have h := RegularArcClock.speedClockDiffeomorph_symm_hasDerivAt qDensity qDensity_smooth
    qDensity_pos qDensity_compact 0 0
  change HasDerivAt qInverse ((qDensity (qInverse 0))⁻¹) 0 at h
  rw [qInverse_zero,qDensity_zero] at h
  norm_num at h
  exact h

private theorem hTotal_hasDerivAt_b : HasDerivAt hTotal (4*Real.pi) b := by
  have hq : HasDerivAt qInverse (80:ℝ) (b-b) := by simpa using qInverse_hasDerivAt_zero
  have hc : HasDerivAt (fun ξ => qInverse (ξ-b)) (80:ℝ) b := by
    simpa only [Function.comp_def,id_eq,mul_one] using
      hq.comp (h := fun ξ : ℝ => ξ-b) b ((hasDerivAt_id b).sub_const b)
  have ht : HasDerivAt (fun s => T s 1) (Real.pi/20) (qInverse (b-b)) := by
    simpa [qInverse_zero] using T_y_hasDerivAt_zero
  convert ht.comp b hc using 1
  · rfl
  · ring

private theorem k0_b : k0 b=4*Real.pi := by
  rw [k0,hadamardFactor_self]
  change deriv hTotal b=4*Real.pi
  exact hTotal_hasDerivAt_b.deriv

private theorem k0_b_pos : 0<k0 b := by rw [k0_b]; positivity

private theorem T_y_negative {s : ℝ} (hs : s∈Icc (-11:ℝ) 0) (hneg : s<0) : T s 1<0 := by
  have ht := T_negative_clock_bounds hs
  have hc : fT s<5/8 := by
    have h := clock_strictMono 0 hneg
    change fT s<fT 0 at h
    rw [fT_zero] at h
    exact h
  have ha : (4*fT s-2)∈Icc (0:ℝ) 1 := ⟨by linarith [ht.1],by linarith⟩
  have hτ := tau_strictMonoOn ha (by norm_num : (1/2:ℝ)∈Icc 0 1)
    (show 4*fT s-2<(1/2:ℝ) by linarith)
  rw [tau_half] at hτ
  have hcos : 0<Real.cos (Real.pi*tau (4*fT s-2)) :=
    Real.cos_pos_of_mem_Ioo ⟨by nlinarith [Real.pi_pos,Real.smoothTransition.nonneg (4*fT s-2)],
      by nlinarith [Real.pi_pos,hτ]⟩
  rw [T,p_K_positiveHalf ⟨by linarith [ht.1],by linarith [ht.2]⟩]
  change -Real.cos (Real.pi*tau (4*fT s-2))<0
  exact neg_neg_of_pos hcos

private theorem T_y_positive {s : ℝ} (hs : s∈Icc (0:ℝ) 11) (hpos : 0<s) : 0<T s 1 := by
  have hc : 5/8<fT s := by
    have h := clock_strictMono 0 hpos
    change fT 0<fT s at h
    rw [fT_zero] at h
    exact h
  have ht := T_padded_clock_bounds (s:=s) ⟨by linarith [hs.1],by linarith [hs.2]⟩
  by_cases hK : fT s≤1
  · rw [T,p_K_positiveHalf ⟨by linarith,hK⟩]
    change 0< -Real.cos (Real.pi*tau (4*fT s-2))
    by_cases hTail : 1≤4*fT s-2
    · rw [tau_one_of_one_le hTail,mul_one,Real.cos_pi]
      norm_num
    · have hτ := tau_strictMonoOn (by norm_num : (1/2:ℝ)∈Icc 0 1)
        ⟨by linarith,by linarith⟩ (show (1/2:ℝ)<4*fT s-2 by linarith)
      rw [tau_half] at hτ
      have hcos := Real.cos_lt_cos_of_nonneg_of_le_pi
        (by linarith [Real.pi_pos] : (0:ℝ)≤Real.pi/2)
        (by nlinarith [Real.pi_pos,Real.smoothTransition.le_one (4*fT s-2)] :
          Real.pi*tau (4*fT s-2)≤Real.pi)
        (by nlinarith [Real.pi_pos,hτ] : Real.pi/2<Real.pi*tau (4*fT s-2))
      rw [Real.cos_pi_div_two] at hcos
      linarith
  by_cases hU : fT s≤3
  · have hy := Ustrip_y_ge_one (t:=fT s) ⟨by linarith,hU⟩
    rw [T,p_U ⟨by linarith,hU⟩]
    change 0<Ustrip (fT s) 1
    linarith
  · rw [T,p_Lupper_even ⟨by linarith,by linarith [ht.2]⟩]
    change 0<7-2*fT s
    linarith [ht.2]

private theorem k0_positive_selected {ξ : ℝ} (hξ : ξ∈(fun s : ℝ => b+q s) '' Ioo (-11:ℝ) 11) :
    0<k0 ξ := by
  rcases hξ with ⟨s,hs,rfl⟩
  have hh : hTotal (b+q s)=T s 1 := by
    unfold hTotal
    rw [show b+q s-b=q s by ring,qInverse_q]
  rcases lt_trichotomy s 0 with hneg|hzero|hpos
  · have hq : q s<0 := by
      have h := q_strictMono hneg
      rw [q_zero] at h
      exact h
    have hnb : b+q s≠b := by linarith
    rw [k0_eq_quotient hnb,hh,show b+q s-b=q s by ring]
    exact div_pos_of_neg_of_neg (T_y_negative ⟨hs.1.le,hneg.le⟩ hneg) hq
  · subst s
    change 0<k0 (b+q 0)
    rw [q_zero,add_zero]
    exact k0_b_pos
  · have hq : 0<q s := by
      have h := q_strictMono hpos
      rw [q_zero] at h
      exact h
    have hnb : b+q s≠b := by linarith
    rw [k0_eq_quotient hnb,hh,show b+q s-b=q s by ring]
    exact div_pos (T_y_positive ⟨hpos.le,hs.2.le⟩ hpos) hq

private def selectedLow : ℝ := min (b+q (-10)) (2-e*sigma Ystar)
private def selectedHigh : ℝ := max (b+q 10) (mu Ystar)
private def leftGuard : ℝ := b+q (-11)
private def rightGuard : ℝ := b+q 11
private def kLeft : ℝ := (leftGuard+selectedLow)/2
private def kRight : ℝ := (rightGuard+selectedHigh)/2
private def kCutoff (ξ : ℝ) : ℝ :=
  tau ((ξ-kLeft)/(selectedLow-kLeft))*tau ((kRight-ξ)/(kRight-selectedHigh))

private theorem selected_left_margin : leftGuard<selectedLow := by
  have hq : q (-11)<q (-10) := q_strictMono (by norm_num)
  have hqneg : q (-11)<0 := by have h := q_strictMono (show (-11:ℝ)<0 by norm_num); simpa [q_zero] using h
  have hb : b<0 := by unfold b; linarith [e_pos]
  have hm : 0<2-e*sigma Ystar := by
    have he := mul_le_mul_of_nonneg_left sigma_Ystar_lt_two.le e_pos.le
    nlinarith [e_le_one_thousandth]
  unfold leftGuard selectedLow
  exact lt_min (by linarith) (by linarith)

private theorem selected_right_margin : selectedHigh<rightGuard := by
  have hq : q 10<q 11 := q_strictMono (by norm_num)
  have hmu := mu_Ystar_lt_xiT
  have hr : xiT (9/80:ℝ)=b+q 11 := by linarith [q_eleven_physical]
  unfold selectedHigh rightGuard
  exact max_lt (by linarith) (by linarith)

private theorem selected_low_lt_high : selectedLow<selectedHigh := by
  have hq : q (-10)<q 10 := q_strictMono (by norm_num)
  exact (min_le_left _ _).trans_lt ((show b+q (-10)<b+q 10 by linarith).trans_le (le_max_left _ _))

private theorem k_cutoff_guards : leftGuard<kLeft ∧ kLeft<selectedLow ∧
    selectedHigh<kRight ∧ kRight<rightGuard := by
  unfold kLeft kRight
  exact ⟨by linarith [selected_left_margin],by linarith [selected_left_margin],
    by linarith [selected_right_margin],by linarith [selected_right_margin]⟩

private theorem kCutoff_smooth : ContDiff ℝ ∞ kCutoff := by unfold kCutoff tau; fun_prop
private theorem kCutoff_nonneg (ξ : ℝ) : 0≤kCutoff ξ :=
  mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)
private theorem kCutoff_le_one (ξ : ℝ) : kCutoff ξ≤1 :=
  (mul_le_mul_of_nonneg_right (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _)).trans
    (by simpa using Real.smoothTransition.le_one ((kRight-ξ)/(kRight-selectedHigh)))

private theorem kCutoff_one {ξ : ℝ} (hξ : ξ∈Icc selectedLow selectedHigh) : kCutoff ξ=1 := by
  have hl : 0<selectedLow-kLeft := sub_pos.mpr k_cutoff_guards.2.1
  have hr : 0<kRight-selectedHigh := sub_pos.mpr k_cutoff_guards.2.2.1
  rw [kCutoff,tau_one_of_one_le ((one_le_div hl).mpr (by linarith [hξ.1])),
    tau_one_of_one_le ((one_le_div hr).mpr (by linarith [hξ.2]))]
  norm_num

private theorem kCutoff_zero_left {ξ : ℝ} (hξ : ξ≤kLeft) : kCutoff ξ=0 := by
  have hl : 0≤selectedLow-kLeft := (sub_pos.mpr k_cutoff_guards.2.1).le
  rw [kCutoff,tau_zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hl),zero_mul]

private theorem kCutoff_zero_right {ξ : ℝ} (hξ : kRight≤ξ) : kCutoff ξ=0 := by
  have hr : 0≤kRight-selectedHigh := (sub_pos.mpr k_cutoff_guards.2.2.1).le
  rw [kCutoff,tau_zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (show kRight-ξ≤0 by linarith) hr),mul_zero]

private theorem kCutoff_support_bound : tsupport kCutoff⊆Icc kLeft kRight := by
  apply closure_minimal _ isClosed_Icc
  intro ξ hξ
  constructor
  · by_contra h
    exact hξ (kCutoff_zero_left (le_of_not_ge h))
  · by_contra h
    exact hξ (kCutoff_zero_right (le_of_not_ge h))

private theorem kCutoff_support_selected {ξ : ℝ} (hξ : ξ∈tsupport kCutoff) :
    ξ∈(fun s : ℝ => b+q s) '' Ioo (-11:ℝ) 11 := by
  have hbnd := kCutoff_support_bound hξ
  have hg : leftGuard<ξ ∧ ξ<rightGuard :=
    ⟨k_cutoff_guards.1.trans_le hbnd.1,hbnd.2.trans_lt k_cutoff_guards.2.2.2⟩
  have hlo : q (-11)<q (qInverse (ξ-b)) := by rw [q_qInverse]; unfold leftGuard at hg; linarith [hg.1]
  have hup : q (qInverse (ξ-b))<q 11 := by rw [q_qInverse]; unfold rightGuard at hg; linarith [hg.2]
  refine ⟨qInverse (ξ-b),⟨q_strictMono.lt_iff_lt.mp hlo,q_strictMono.lt_iff_lt.mp hup⟩,?_⟩
  change b+q (qInverse (ξ-b))=ξ
  rw [q_qInverse]
  ring

private theorem kCutoff_actual_T {s : ℝ} (hs : s∈Icc (-10:ℝ) 10) : kCutoff (xi (T s))=1 := by
  have hq := q_T_coordinates (s:=s) ⟨by linarith [hs.1],by linarith [hs.2]⟩
  have hlo := q_strictMono.monotone hs.1
  have hup := q_strictMono.monotone hs.2
  have hx : xi (T s)=b+q s := by unfold xi; linarith
  apply kCutoff_one
  rw [hx]
  exact ⟨(min_le_left _ _).trans (by linarith), (show b+q s≤b+q 10 by linarith).trans (le_max_left _ _)⟩

private theorem mu_rectangle_lower {y : ℝ} (hy : |y|≤Ystar) : 2-e*sigma Ystar≤mu y := by
  have hx : (2:ℝ)≤xMeven y := by unfold xMeven; linarith [Real.cos_le_one (Real.pi*(tau (2*y)+tau (-2*y)))]
  have hσ := sigma_strictMonoOn.monotoneOn (abs_nonneg y) (by norm_num [Ystar]) hy
  have heven : sigma |y|=sigma y := by
    by_cases hh : 0≤y
    · rw [abs_of_nonneg hh]
    · rw [abs_of_neg (lt_of_not_ge hh),sigma_reflect]
  rw [heven] at hσ
  have he := mul_le_mul_of_nonneg_left hσ e_pos.le
  unfold mu
  linarith

private theorem kCutoff_actual_M {s : ℝ} (hs : s∈Icc (-11:ℝ) 11) : kCutoff (xi (M s))=1 := by
  have hy : |M s 1|≤Ystar := M_padded_y_bounds hs
  rw [M_actual_mu hs]
  apply kCutoff_one
  exact ⟨(min_le_right _ _).trans (mu_rectangle_lower hy),(mu_upper hy).trans (le_max_right _ _)⟩

private def kbase (u : ℝ) : ℝ := 1/sigma u
private def k (ξ : ℝ) : ℝ := kCutoff ξ*k0 ξ+(1-kCutoff ξ)*kbase (ξ-b)

private theorem kbase_smooth : ContDiff ℝ ∞ kbase :=
  contDiff_const.div sigma_smooth (fun u => (sigma_pos u).ne')
private theorem kbase_pos (u : ℝ) : 0<kbase u := div_pos (by norm_num) (sigma_pos u)
private theorem k_smooth : ContDiff ℝ ∞ k :=
  (kCutoff_smooth.mul k0_smooth).add ((contDiff_const.sub kCutoff_smooth).mul
    (kbase_smooth.comp (contDiff_id.sub contDiff_const)))

private theorem k_pos (ξ : ℝ) : 0<k ξ := by
  have h0 := kCutoff_nonneg ξ
  have h1 := kCutoff_le_one ξ
  by_cases hz : kCutoff ξ=0
  · simpa only [k,hz,zero_mul,sub_zero,one_mul,zero_add] using kbase_pos (ξ-b)
  have hs : ξ∈tsupport kCutoff := subset_tsupport kCutoff hz
  have hk0 := k0_positive_selected (kCutoff_support_selected hs)
  have hfirst := mul_pos (lt_of_le_of_ne h0 (Ne.symm hz)) hk0
  have hsecond := mul_nonneg (show 0≤1-kCutoff ξ by linarith) (kbase_pos (ξ-b)).le
  exact add_pos_of_pos_of_nonneg hfirst hsecond

private theorem sigma_ge_one (u : ℝ) : 1≤sigma u := by
  nlinarith [sigma_sq u,sigma_pos u,sq_nonneg u]

private theorem sigma_ge_self (u : ℝ) : u≤sigma u := by
  nlinarith [sigma_sq u,sigma_pos u,sq_nonneg (sigma u-u)]

private theorem sigma_one_lt_two : sigma 1<2 := by
  nlinarith [sigma_sq 1,sigma_pos 1]

private theorem kbase_le_one (u : ℝ) : kbase u≤1 := by
  rw [kbase,div_le_iff₀ (sigma_pos u)]
  simpa using sigma_ge_one u

private theorem kbase_mul_self_le_one {u : ℝ} (_hu : 0<u) : u*kbase u≤1 := by
  change u*(1/sigma u)≤1
  rw [mul_one_div,div_le_iff₀ (sigma_pos u)]
  simpa using sigma_ge_self u

private def Kguard (t : ℝ) : ℝ := 40*xi (Kstrip t)-Kstrip t 1

private theorem Kguard_hasDerivAt (t : ℝ) : HasDerivAt Kguard
    (40*(2-e*(Kstrip t 1/sigma (Kstrip t 1))*kSlope t)-kSlope t) t :=
  ((xi_Kstrip_hasDerivAt t).const_mul 40).sub (Kstrip_y_hasDerivAt t)

private theorem Kguard_strictMono : StrictMono Kguard := by
  apply strictMono_of_deriv_pos
  intro t
  have hquot := (abs_le.mp (sigma_quotient_abs_le (Kstrip t 1))).2
  have hprod := mul_le_mul_of_nonneg_right hquot (kSlope_nonneg t)
  have he : e*((Kstrip t 1/sigma (Kstrip t 1))*kSlope t)≤1/64 := by
    have hprod' : (Kstrip t 1/sigma (Kstrip t 1))*kSlope t≤16*Real.pi := by
      have hprod'' : (Kstrip t 1/sigma (Kstrip t 1))*kSlope t≤kSlope t := by simpa only [one_mul] using hprod
      exact hprod''.trans (kSlope_le t)
    exact (mul_le_mul_of_nonneg_left hprod' e_pos.le).trans e_mul_pi_bound
  rw [(Kguard_hasDerivAt t).deriv]
  have hπ := Real.pi_lt_four
  have hks := kSlope_le t
  nlinarith

private theorem Kguard_crossing : Kguard (5/8:ℝ)=40*b := by
  unfold Kguard xi
  rw [Kstrip_crossing_y,sigma_zero]
  change 40*((-4+2*(5/8:ℝ))-e*1)-0=40*b
  unfold b
  ring

private theorem Ustrip_y_le_three {t : ℝ} (ht : t∈Icc (1:ℝ) 3) : Ustrip t 1≤3 := by
  have hr : uParameter t∈Icc (0:ℝ) 1 := by unfold uParameter; constructor <;> linarith [ht.1,ht.2]
  have hb : (1-uParameter t)*tau (uParameter t)≤1/2 := by
    by_cases hh : uParameter t≤1/2
    · have hτ := tau_strictMonoOn.monotoneOn hr (by norm_num : (1/2:ℝ)∈Icc 0 1) hh
      rw [tau_half] at hτ
      have hmul := mul_le_mul_of_nonneg_left hτ (show 0≤1-uParameter t by linarith [hr.2])
      nlinarith [hr.1]
    · have hmul := mul_le_mul_of_nonneg_left (Real.smoothTransition.le_one (uParameter t))
        (show 0≤1-uParameter t by linarith [hr.2])
      nlinarith
  rw [Ustrip_coordinates]
  change 1+4*(1-uParameter t)*tau (uParameter t)≤3
  linarith

private theorem T_y_le_three {s : ℝ} (hs : s∈Icc (-11:ℝ) 11) : T s 1≤3 := by
  have ht := T_padded_clock_bounds (s:=s) ⟨by linarith [hs.1],by linarith [hs.2]⟩
  by_cases hK : fT s≤1
  · rw [T,p_K_positiveHalf ⟨by linarith [ht.1],hK⟩]
    change -Real.cos (Real.pi*tau (4*fT s-2))≤3
    linarith [Real.neg_one_le_cos (Real.pi*tau (4*fT s-2))]
  by_cases hU : fT s≤3
  · rw [T,p_U ⟨by linarith,hU⟩]
    exact Ustrip_y_le_three ⟨by linarith,hU⟩
  · rw [T,p_Lupper_even ⟨by linarith,by linarith [ht.2]⟩]
    change 7-2*fT s≤3
    linarith

private theorem rawXi_strictMonoOn : StrictMonoOn rawXi (Icc (11/20:ℝ) (69/20)) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _) rawXi_smooth.continuous.continuousOn
  exact fun t ht => rawXi_deriv_pos (interior_subset ht)

private theorem rawXi_one : rawXi 1=-2-e*sigma 1 := by
  rw [rawXi,p_K_positiveHalf (by norm_num)]
  change (-4+2*(1:ℝ))-e*sigma (-Real.cos (Real.pi*tau (4*1-2)))=-2-e*sigma 1
  norm_num only at *
  rw [tau_one_of_one_le (by norm_num : (1:ℝ)≤2)]
  simp only [mul_one,Real.cos_pi,neg_neg]

private theorem q_outside_K_lower {s : ℝ} (hs : s∈Icc (-11:ℝ) 11) (ht : 1≤fT s) :
    1/2≤q s := by
  have hc := T_padded_clock_bounds (s:=s) ⟨by linarith [hs.1],by linarith [hs.2]⟩
  have hm := rawXi_strictMonoOn.monotoneOn (by norm_num : (1:ℝ)∈Icc (11/20) (69/20)) hc ht
  rw [rawXi_one] at hm
  have hq : q s=rawXi (fT s)-b := q_eq_local hs
  rw [hq]
  unfold b
  have he := mul_le_mul_of_nonneg_left sigma_one_lt_two.le e_pos.le
  nlinarith [e_le_one_thousandth,e_pos]

private theorem k0_selected_le_forty {ξ : ℝ}
    (hξ : ξ∈(fun s : ℝ => b+q s) '' Ioo (-11:ℝ) 11) : k0 ξ≤40 := by
  rcases hξ with ⟨s,hs,rfl⟩
  change k0 (b+q s)≤40
  by_cases hz : s=0
  · subst s
    rw [q_zero,add_zero,k0_b]
    nlinarith [Real.pi_lt_four]
  have hqne : q s≠0 := by
    intro hq
    apply hz
    exact q_strictMono.injective (by simpa only [q_zero] using hq)
  have hnb : b+q s≠b := fun h => hqne (by linarith)
  have hh : hTotal (b+q s)=T s 1 := by
    unfold hTotal
    rw [show b+q s-b=q s by ring,qInverse_q]
  rw [k0_eq_quotient hnb,hh,show b+q s-b=q s by ring]
  by_cases hK : fT s≤1
  · have hc := T_padded_clock_bounds (s:=s) ⟨by linarith [hs.1],by linarith [hs.2]⟩
    have heq : T s=Kstrip (fT s) := p_K_positiveHalf ⟨by linarith [hc.1],hK⟩
    have hx : xi (Kstrip (fT s))=b+q s := by
      rw [←heq]
      have h := q_T_coordinates ⟨hs.1.le,hs.2.le⟩
      unfold xi
      linarith
    have hg : Kguard (fT s)=40*(b+q s)-T s 1 := by
      unfold Kguard
      rw [hx,←heq]
    by_cases hneg : s<0
    · have hf : fT s≤5/8 := by
        have h := (clock_strictMono 0).monotone hneg.le
        change fT s≤fT 0 at h
        rwa [fT_zero] at h
      have hbnd := Kguard_strictMono.monotone hf
      rw [hg,Kguard_crossing] at hbnd
      have hq : q s<0 := by have h := q_strictMono hneg; simpa only [q_zero] using h
      exact (div_le_iff_of_neg hq).mpr (by linarith)
    · have hf : 5/8≤fT s := by
        have h := (clock_strictMono 0).monotone (le_of_not_gt hneg)
        change fT 0≤fT s at h
        rwa [fT_zero] at h
      have hbnd := Kguard_strictMono.monotone hf
      rw [Kguard_crossing,hg] at hbnd
      have hq : 0<q s := by
        have hpos : 0<s := lt_of_le_of_ne (le_of_not_gt hneg) (Ne.symm hz)
        have h := q_strictMono hpos
        simpa only [q_zero] using h
      exact (div_le_iff₀ hq).mpr (by linarith)
  · have hlo := q_outside_K_lower ⟨hs.1.le,hs.2.le⟩ (le_of_not_ge hK)
    have hhi := T_y_le_three ⟨hs.1.le,hs.2.le⟩
    exact (div_le_iff₀ (show 0<q s by linarith)).mpr (by nlinarith)

private theorem hTotal_selected_le_three {ξ : ℝ}
    (hξ : ξ∈(fun s : ℝ => b+q s) '' Ioo (-11:ℝ) 11) : hTotal ξ≤3 := by
  rcases hξ with ⟨s,hs,rfl⟩
  change hTotal (b+q s)≤3
  unfold hTotal
  rw [show b+q s-b=q s by ring,qInverse_q]
  exact T_y_le_three ⟨hs.1.le,hs.2.le⟩

private theorem k_le_forty (ξ : ℝ) : k ξ≤40 := by
  have hc0 := kCutoff_nonneg ξ
  have hc1 := kCutoff_le_one ξ
  have hb := kbase_le_one (ξ-b)
  by_cases hz : kCutoff ξ=0
  · simpa only [k,hz,zero_mul,sub_zero,one_mul,zero_add] using hb.trans (by norm_num : (1:ℝ)≤40)
  have hs := kCutoff_support_selected (subset_tsupport kCutoff hz)
  have hk0 := k0_selected_le_forty hs
  have ha := mul_le_mul_of_nonneg_left hk0 hc0
  have ha' := mul_le_mul_of_nonneg_left hb (show 0≤1-kCutoff ξ by linarith)
  unfold k
  nlinarith

private theorem k_positive_radial_bound {u : ℝ} (hu : 0<u) : 0<u*k (b+u) ∧ u*k (b+u)≤3 := by
  refine ⟨mul_pos hu (k_pos (b+u)),?_⟩
  have hc0 := kCutoff_nonneg (b+u)
  have hc1 := kCutoff_le_one (b+u)
  have hb := kbase_mul_self_le_one hu
  by_cases hz : kCutoff (b+u)=0
  · simpa only [k,hz,zero_mul,sub_zero,one_mul,zero_add,show b+u-b=u by ring] using
      hb.trans (by norm_num : (1:ℝ)≤3)
  have hs := kCutoff_support_selected (subset_tsupport kCutoff hz)
  have hh := hTotal_selected_le_three hs
  have heq : u*k0 (b+u)=hTotal (b+u) := by
    rw [k0_factor]
    ring
  have ha := mul_le_mul_of_nonneg_left (show u*k0 (b+u)≤3 by rw [heq]; exact hh) hc0
  have ha' := mul_le_mul_of_nonneg_left hb (show 0≤1-kCutoff (b+u) by linarith)
  unfold k
  rw [show b+u-b=u by ring]
  nlinarith

private def P (x : Plane) : Plane :=
  ![b+x 0+e*sigma (k (b+x 0)*x 1),k (b+x 0)*x 1]
private def PInverse (x : Plane) : Plane := ![xi x-b,x 1/k (xi x)]

private theorem P_smooth : ContDiff ℝ ∞ P := by
  have hk : ContDiff ℝ ∞ (fun x : Plane => k (b+x 0)) :=
    k_smooth.comp (contDiff_const.add (contDiff_apply ℝ ℝ 0))
  have hy := hk.mul (contDiff_apply ℝ ℝ 1)
  apply contDiff_pi.mpr
  intro i
  fin_cases i
  · exact (contDiff_const.add (contDiff_apply ℝ ℝ 0)).add (contDiff_const.mul (sigma_smooth.comp hy))
  · exact hy

private theorem PInverse_smooth : ContDiff ℝ ∞ PInverse := by
  apply contDiff_pi.mpr
  intro i
  fin_cases i
  · exact xi_smooth.sub contDiff_const
  · exact (contDiff_apply ℝ ℝ 1).div (k_smooth.comp xi_smooth) (fun x => (k_pos (xi x)).ne')

private theorem xi_P (x : Plane) : xi (P x)=b+x 0 := by
  change b+x 0+e*sigma (k (b+x 0)*x 1)-e*sigma (k (b+x 0)*x 1)=b+x 0
  ring

private theorem PInverse_P (x : Plane) : PInverse (P x)=x := by
  ext i
  fin_cases i
  · change xi (P x)-b=x 0
    rw [xi_P]
    ring
  · change k (b+x 0)*x 1/k (xi (P x))=x 1
    rw [xi_P]
    exact mul_div_cancel_left₀ (x 1) (k_pos (b+x 0)).ne'

private theorem P_PInverse (x : Plane) : P (PInverse x)=x := by
  have he : b+(xi x-b)=xi x := by ring
  have hy : k (xi x)*(x 1/k (xi x))=x 1 :=
    mul_div_cancel₀ (x 1) (k_pos (xi x)).ne'
  ext i
  fin_cases i
  · change b+(xi x-b)+e*sigma (k (b+(xi x-b))*(x 1/k (xi x)))=x 0
    rw [he,hy]
    unfold xi
    ring
  · change k (b+(xi x-b))*(x 1/k (xi x))=x 1
    rw [he]
    exact hy

private def PDiffeomorph : Plane ≃ₘ⟮𝓘(ℝ,Plane),𝓘(ℝ,Plane)⟯ Plane where
  toFun := P
  invFun := PInverse
  left_inv := PInverse_P
  right_inv := P_PInverse
  contMDiff_toFun := P_smooth.contMDiff
  contMDiff_invFun := PInverse_smooth.contMDiff

private theorem k_actual_T_factor {s : ℝ} (hs : s∈Icc (-10:ℝ) 10) :
    k (b+q s)*q s=T s 1 := by
  have hq := q_T_coordinates (s:=s) ⟨by linarith [hs.1],by linarith [hs.2]⟩
  have hx : xi (T s)=b+q s := by unfold xi; linarith
  have hχ : kCutoff (b+q s)=1 := by rw [←hx]; exact kCutoff_actual_T hs
  have hh : hTotal (b+q s)=T s 1 := by
    unfold hTotal
    rw [show b+q s-b=q s by ring,qInverse_q]
  unfold k
  rw [hχ]
  simp only [one_mul,sub_self,zero_mul,add_zero]
  rw [k0_factor] at hh
  rw [show b+q s-b=q s by ring] at hh
  linarith [mul_comm (q s) (k0 (b+q s))]

private theorem P_Nq_horizontal {s : ℝ} (hs : s∈Icc (-10:ℝ) 10) : P (Nq ![s,0])=T s := by
  have hq := q_T_coordinates (s:=s) ⟨by linarith [hs.1],by linarith [hs.2]⟩
  rw [Nq_horizontal]
  ext i
  fin_cases i
  · change b+q s+e*sigma (k (b+q s)*q s)=T s 0
    rw [k_actual_T_factor hs]
    linarith
  · change k (b+q s)*q s=T s 1
    exact k_actual_T_factor hs

private theorem p_V {t : ℝ} (ht : t∈Icc (4:ℝ) 6) :
    p t=TwoBoxProjection.project (TwoBoxTangleClosure.lowerConnection (t-4)) := by
  have hh := p_piece (3:Fin 8) (s:=t-4)
    (by norm_num [TwoBoxClosedCurve.arcLength,TwoBoxClosedCurve.pairIndex,
      TwoBoxClosedCurve.connectionLength]; constructor <;> linarith [ht.1,ht.2])
  simpa [TwoBoxClosedCurve.arcOffset,TwoBoxClosedCurve.prescribedArc,
    TwoBoxClosedCurve.pairIndex,TwoBoxClosedCurve.actualConnection] using hh

private theorem p_Kback {t : ℝ} (ht : t∈Icc (6:ℝ) 7) :
    p t=TwoBoxProjection.project (TwoBoxTangleClosure.leftBox (decreasingWord 1) 1 (7-t)) := by
  have hh := p_piece (4:Fin 8) (s:=t-6)
    (by norm_num [TwoBoxClosedCurve.arcLength]; constructor <;> linarith [ht.1,ht.2])
  convert hh using 1
  · simp [TwoBoxClosedCurve.arcOffset]
  · simp [TwoBoxClosedCurve.prescribedArc,TwoBoxClosedCurve.pairIndex,
      TwoBoxClosedCurve.directedBox]
    congr 2
    ring

private def reflection (x : Plane) : Plane := ![x 0,-x 1]

private theorem p_reflected {t : ℝ} (ht : t∈Icc (1/2:ℝ) (7/2)) :
    p (7-t)=reflection (p t) := by
  by_cases hK : t≤1
  · rw [p_Kback ⟨by linarith,by linarith [ht.1]⟩,p_K ⟨by linarith [ht.1],hK⟩]
    rw [show 7-(7-t)=t by ring]
    ext i
    fin_cases i <;> simp [reflection,TwoBoxProjection.project,TwoBoxTangleClosure.leftBox,
      TwoBoxTangleClosure.leftPlacement,NormalizedIntegerTangle.normalizedMap,
      SmoothTwistBox.strandSign]
  by_cases hU : t≤3
  · rw [p_V ⟨by linarith,by linarith⟩,p_U ⟨by linarith,hU⟩]
    have ha : 2-(7-t-4)=t-1 := by ring
    ext i
    fin_cases i <;> simp [reflection,TwoBoxProjection.project,TwoBoxTangleClosure.lowerConnection,ha]
  · rw [p_Lupper_even ⟨by linarith [ht.2],by linarith⟩,
      p_Lupper_even ⟨by linarith,by linarith [ht.2]⟩]
    ext i
    fin_cases i
    · change xTeven (7-2*(7-t))=xTeven (7-2*t)
      rw [show 7-2*(7-t)=-(7-2*t) by ring,xTeven_reflect]
    · change 7-2*(7-t)=-(7-2*t)
      ring

private theorem Btm_reflected_T {s : ℝ} (hs : s∈Icc (-11:ℝ) 11) :
    Btm s=reflection (T (-s)) := by
  unfold Btm T
  rw [fB_reflect]
  have hc := T_padded_clock_bounds (s:=(-s)) ⟨by linarith [hs.2],by linarith [hs.1]⟩
  exact p_reflected ⟨by linarith [hc.1],by linarith [hc.2]⟩

private theorem P_Nq_vertical {s : ℝ} (hs : s∈Icc (-10:ℝ) 10) : P (Nq ![0,s])=Btm s := by
  rw [Btm_reflected_T ⟨by linarith [hs.1],by linarith [hs.2]⟩,Nq_vertical]
  have ht : (-s)∈Icc (-10:ℝ) 10 := ⟨by linarith [hs.2],by linarith [hs.1]⟩
  have hq := q_T_coordinates (s:=(-s)) ⟨by linarith [hs.2],by linarith [hs.1]⟩
  have hfactor := k_actual_T_factor ht
  ext i
  fin_cases i
  · change b+q (-s)+e*sigma (k (b+q (-s))*(-q (-s)))=T (-s) 0
    rw [mul_neg,hfactor,sigma_reflect]
    linarith
  · change k (b+q (-s))*(-q (-s))= -T (-s) 1
    rw [mul_neg,hfactor]

private theorem xMpos_deriv_nonneg (y : ℝ) : 0≤deriv xMpos y := by
  rw [(xMpos_hasDerivAt y).deriv]
  have hs := Real.sin_nonneg_of_nonneg_of_le_pi
    (mul_nonneg Real.pi_pos.le (Real.smoothTransition.nonneg (2*y)))
    (by nlinarith [Real.pi_pos,Real.smoothTransition.le_one (2*y)] : Real.pi*tau (2*y)≤Real.pi)
  exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) Real.pi_pos.le) (tauSlope_nonneg _)) hs

private theorem xTpos_deriv_nonpos (y : ℝ) : deriv xTpos y≤0 := by
  have hm := xMpos_deriv_nonneg y
  rw [(xMpos_hasDerivAt y).deriv] at hm
  rw [(xTpos_hasDerivAt y).deriv]
  nlinarith

private theorem xiT_hasDerivAt (y : ℝ) : HasDerivAt xiT
    (deriv xTpos y-e*(y/sigma y)) y := by
  exact ((xTpos_smooth.differentiable (by simp) y).hasDerivAt).sub
    ((sigma_hasDerivAt y).const_mul e)

private theorem xiT_deriv_neg {y : ℝ} (hy : 0<y) : deriv xiT y<0 := by
  rw [(xiT_hasDerivAt y).deriv]
  have he := mul_pos e_pos (div_pos hy (sigma_pos y))
  linarith [xTpos_deriv_nonpos y]

private theorem xiT_strictAntiOn : StrictAntiOn xiT (Ici (0:ℝ)) := by
  apply strictAntiOn_of_deriv_neg (convex_Ici _) xiT_smooth.continuous.continuousOn
  intro y hy
  rw [interior_Ici] at hy
  exact xiT_deriv_neg hy

private theorem physicalH_deriv_identity {y : ℝ} (hy : |y|≤Ystar) :
    deriv xiT (physicalH y)*deriv physicalH y=deriv mu y := by
  have heq : EqOn (xiT ∘ physicalH) mu (Icc (-Ystar) Ystar) := by
    intro z hz
    exact physicalH_inverse_spec (abs_le.mpr hz)
  have hder := deriv_eq_of_eqOn_closed (show -Ystar<Ystar by norm_num [Ystar])
    (xiT_smooth.comp physicalH_smooth) mu_smooth heq (abs_le.mp hy)
  have hc := ((xiT_smooth.differentiable (by simp) (physicalH y)).hasDerivAt).comp
    (h := physicalH) y ((physicalH_smooth.differentiable (by simp) y).hasDerivAt)
  rw [hc.deriv] at hder
  exact hder

private theorem mu_deriv_formula {y : ℝ} (hy : y∈Icc (0:ℝ) (1/2)) :
    deriv mu y=deriv xMpos y-e*(y/sigma y) := by
  rw [deriv_eq_of_eqOn_closed (by norm_num : (0:ℝ)<1/2) mu_smooth muPos_smooth
    (fun z hz => mu_eq_pos hz.1) hy,(muPos_hasDerivAt y).deriv]

private theorem mu_deriv_lower {y : ℝ} (hy : y∈Icc (0:ℝ) (1/2)) :
    -e*(y/sigma y)≤deriv mu y := by
  rw [mu_deriv_formula hy]
  linarith [xMpos_deriv_nonneg y]

private theorem mu_lt_xiT_central {y : ℝ} (hy : y∈Ico (0:ℝ) (1/4)) : mu y<xiT y := by
  have hτ := tau_strictMonoOn ⟨by linarith [hy.1],by linarith [hy.2]⟩
    (by norm_num : (1/2:ℝ)∈Icc 0 1) (show 2*y<(1/2:ℝ) by linarith [hy.2])
  rw [tau_half] at hτ
  have hc : 0<Real.cos (Real.pi*tau (2*y)) := Real.cos_pos_of_mem_Ioo
    ⟨by nlinarith [Real.pi_pos,Real.smoothTransition.nonneg (2*y)],by nlinarith [Real.pi_pos,hτ]⟩
  rw [mu_eq_pos hy.1]
  unfold muPos xiT xMpos xTpos
  linarith

private theorem physicalH_gt_central {y : ℝ} (hy : y∈Ico (0:ℝ) (1/4)) : y<physicalH y := by
  have hY : |y|≤Ystar := by rw [abs_of_nonneg hy.1]; norm_num [Ystar] at *; linarith [hy.2]
  have hH := physicalH_between hY
  have hspec := physicalH_inverse_spec hY
  have hmu := mu_lt_xiT_central hy
  by_contra h
  have hm := xiT_strictAntiOn.antitoneOn (show 0≤physicalH y by linarith [hH.1]) hy.1
    (le_of_not_gt h)
  rw [hspec] at hm
  exact (not_le_of_gt hmu) hm

private theorem square_sigma_order {y H : ℝ} (hy : 0≤y) (hH : y<H) :
    y^2*sigma H<H^2*sigma y := by
  have hσ := sigma_strictMonoOn hy (show 0≤H by linarith) hH
  have hinv : 1/sigma H<1/sigma y := one_div_lt_one_div_of_lt (sigma_pos y) hσ
  have hid (r : ℝ) : r^2/sigma r=sigma r-1/sigma r := by
    apply (div_eq_iff (sigma_pos r).ne').mpr
    rw [sub_mul,div_mul_cancel₀ _ (sigma_pos r).ne']
    nlinarith [sigma_sq r]
  have hr : y^2/sigma y<H^2/sigma H := by rw [hid y,hid H]; linarith
  exact (div_lt_div_iff₀ (sigma_pos y) (sigma_pos H)).mp hr

private theorem physicalH_deriv_nonpos_outer {y : ℝ}
    (hy : y∈Icc (1/4:ℝ) Ystar) : deriv physicalH y<0 := by
  have hY : |y|≤Ystar := by rw [abs_of_nonneg (by linarith [hy.1])]; exact hy.2
  have hH := physicalH_between hY
  have hdξ := xiT_deriv_neg (y:=physicalH y) (by linarith [hH.1])
  have hdμ := mu_deriv_pos (y:=y) ⟨hy.1,by norm_num [Ystar] at *; linarith [hy.2]⟩
  have hid := physicalH_deriv_identity hY
  by_contra hh
  have hp := mul_nonpos_of_nonpos_of_nonneg hdξ.le (le_of_not_gt hh)
  linarith

private theorem physicalH_radial_numerator_pos {y : ℝ} (hy : y∈Icc (0:ℝ) Ystar) :
    0<physicalH y-y*deriv physicalH y := by
  have hY : |y|≤Ystar := by rw [abs_of_nonneg hy.1]; exact hy.2
  have hH := physicalH_between hY
  by_cases houter : 1/4≤y
  · have hdH := physicalH_deriv_nonpos_outer ⟨houter,hy.2⟩
    have hm := mul_nonpos_of_nonneg_of_nonpos hy.1 hdH.le
    linarith [hH.1]
  · have hcent : y∈Ico (0:ℝ) (1/4) := ⟨hy.1,lt_of_not_ge houter⟩
    have horder := physicalH_gt_central hcent
    by_cases hnonpos : deriv physicalH y≤0
    · have hm := mul_nonpos_of_nonneg_of_nonpos hy.1 hnonpos
      linarith [hH.1]
    · have hDH : 0<deriv physicalH y := lt_of_not_ge hnonpos
      have hid := physicalH_deriv_identity hY
      rw [(xiT_hasDerivAt (physicalH y)).deriv] at hid
      have hlower := mu_deriv_lower (y:=y) ⟨hy.1,by linarith [hcent.2]⟩
      have hneg := mul_nonpos_of_nonpos_of_nonneg (xTpos_deriv_nonpos (physicalH y)) hDH.le
      have hquot : (physicalH y/sigma (physicalH y))*deriv physicalH y≤y/sigma y := by
        nlinarith [e_pos]
      have hquot' : physicalH y*deriv physicalH y*sigma y≤y*sigma (physicalH y) := by
        have hm := (div_le_div_iff₀ (sigma_pos (physicalH y)) (sigma_pos y)).mp
          (show physicalH y*deriv physicalH y/sigma (physicalH y)≤y/sigma y by
            simpa only [div_mul_eq_mul_div] using hquot)
        exact hm
      have hord := square_sigma_order hy.1 horder
      by_contra hh
      have hbad : physicalH y≤y*deriv physicalH y := by linarith
      have hp := mul_le_mul_of_nonneg_left hbad
        (mul_nonneg (show 0≤physicalH y by linarith [hH.1]) (sigma_pos y).le)
      have hp' := mul_le_mul_of_nonneg_left hquot' hy.1
      nlinarith

private theorem physicalH_deriv_reflect (y : ℝ) : deriv physicalH (-y)= -deriv physicalH y := by
  have hh := ((physicalH_smooth.differentiable (by simp) (-y)).hasDerivAt).comp
    (h := fun s : ℝ => -s) y ((hasDerivAt_id y).neg)
  have heq : (fun s : ℝ => physicalH (-s))=physicalH := funext physicalH_reflect
  have h : HasDerivAt physicalH (-deriv physicalH (-y)) y := by
    simpa only [Function.comp_def,mul_neg,mul_one,heq] using hh
  have hd := h.deriv
  linarith

private theorem physicalH_radial_numerator_pos_all {y : ℝ} (hy : |y|≤Ystar) :
    0<physicalH y-y*deriv physicalH y := by
  by_cases hpos : 0≤y
  · exact physicalH_radial_numerator_pos ⟨hpos,by rwa [abs_of_nonneg hpos] at hy⟩
  · have hneg : y<0 := lt_of_not_ge hpos
    have hp := physicalH_radial_numerator_pos (y:=(-y))
      ⟨by linarith,by rwa [abs_of_neg hneg] at hy⟩
    rw [physicalH_reflect,physicalH_deriv_reflect] at hp
    nlinarith

private def rphys (y : ℝ) : ℝ := y/physicalH y

private theorem rphys_hasDerivAt {y : ℝ} (hy : |y|≤Ystar) : HasDerivAt rphys
    ((physicalH y-y*deriv physicalH y)/(physicalH y)^2) y := by
  have hH := physicalH_between hy
  change HasDerivAt (fun z : ℝ => z/physicalH z)
    ((physicalH y-y*deriv physicalH y)/(physicalH y)^2) y
  simpa only [one_mul,id_eq] using (hasDerivAt_id y).fun_div
    ((physicalH_smooth.differentiable (by simp) y).hasDerivAt)
    (show physicalH y≠0 by linarith [hH.1])

private theorem rphys_deriv_pos {y : ℝ} (hy : |y|≤Ystar) : 0<deriv rphys y := by
  rw [(rphys_hasDerivAt hy).deriv]
  have hH := physicalH_between hy
  exact div_pos (physicalH_radial_numerator_pos_all hy)
    (sq_pos_of_pos (by linarith [hH.1]))

private theorem rphys_strictMonoOn : StrictMonoOn rphys (Icc (-Ystar) Ystar) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
    (continuous_id.continuousOn.div physicalH_smooth.continuous.continuousOn (fun y hy => by
      have hH := physicalH_between (abs_le.mpr hy)
      linarith [hH.1]))
  intro y hy
  have hyy : y∈Icc (-Ystar) Ystar := interior_subset hy
  exact rphys_deriv_pos (abs_le.mpr hyy)

private theorem rphys_reflect (y : ℝ) : rphys (-y)= -rphys y := by
  unfold rphys
  rw [physicalH_reflect,neg_div]

private def Ut (y : ℝ) : ℝ := mu y-b

private theorem Ut_gt_four {y : ℝ} (hy : |y|≤Ystar) : 4<Ut y := by
  have hm := mu_rectangle_lower hy
  have he := mul_le_mul_of_nonneg_left sigma_Ystar_lt_two.le e_pos.le
  unfold Ut b
  nlinarith [e_pos,e_le_one_thousandth]

private theorem k_actual_M_factor {s : ℝ} (hs : s∈Icc (-11:ℝ) 11) :
    Ut (M s 1)*k (mu (M s 1))=physicalH (M s 1) := by
  have hy := M_padded_y_bounds hs
  have hχ : kCutoff (mu (M s 1))=1 := by rw [←M_actual_mu hs]; exact kCutoff_actual_M hs
  unfold k Ut
  rw [hχ]
  simp only [one_mul,sub_self,zero_mul,add_zero]
  rw [←k0_factor,physicalH_graph hy]

private def Rt (s : ℝ) : ℝ := M s 1/(Ut (M s 1)*k (mu (M s 1)))

private theorem Rt_actual_physical {s : ℝ} (hs : s∈Icc (-11:ℝ) 11) :
    Rt s=rphys (M s 1) := by
  unfold Rt rphys
  rw [k_actual_M_factor hs]

/- The actual BEFORE-only prefix normalizes the chosen frozen bump without
   changing any frozen model/source or asserting an AFTER normalization. -/
private def explicitCutoff (s : ℝ) : ℝ := tau (3-2*s)*tau (3+2*s)

private theorem explicitCutoff_smooth : ContDiff ℝ ∞ explicitCutoff := by
  unfold explicitCutoff tau
  fun_prop

private theorem explicitCutoff_eq_abs (s : ℝ) : explicitCutoff s=tau (3-2*|s|) := by
  by_cases h : 0≤s
  · rw [explicitCutoff,abs_of_nonneg h,tau_one_of_one_le (by linarith : (1:ℝ)≤3+2*s),mul_one]
  · rw [explicitCutoff,abs_of_neg (lt_of_not_ge h),tau_one_of_one_le (by linarith : (1:ℝ)≤3-2*s),one_mul]
    congr 1
    ring

private theorem explicitCutoff_nonneg (s : ℝ) : 0≤explicitCutoff s :=
  mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)

private theorem explicitCutoff_le_one (s : ℝ) : explicitCutoff s≤1 := by
  rw [explicitCutoff_eq_abs]
  exact Real.smoothTransition.le_one _

private theorem explicitCutoff_one {s : ℝ} (hs : |s|≤1) : explicitCutoff s=1 := by
  rw [explicitCutoff_eq_abs,tau_one_of_one_le (by linarith : (1:ℝ)≤3-2*|s|)]

private theorem explicitCutoff_zero {s : ℝ} (hs : 3/2≤|s|) : explicitCutoff s=0 := by
  rw [explicitCutoff_eq_abs,tau_zero_of_nonpos (by linarith : 3-2*|s|≤0)]

private theorem explicitCutoff_reflect (s : ℝ) : explicitCutoff (-s)=explicitCutoff s := by
  simp only [explicitCutoff_eq_abs,abs_neg]

private theorem explicitCutoff_hasDerivAt (s : ℝ) : HasDerivAt explicitCutoff
    ((-2*tauSlope (3-2*s))*tau (3+2*s)+tau (3-2*s)*(2*tauSlope (3+2*s))) s := by
  have hleft := (tau_hasDerivAt (3-2*s)).comp s
    ((hasDerivAt_const s (3:ℝ)).sub ((hasDerivAt_id s).const_mul 2))
  have hright := (tau_hasDerivAt (3+2*s)).comp s
    ((hasDerivAt_const s (3:ℝ)).add ((hasDerivAt_id s).const_mul 2))
  convert hleft.mul hright using 1
  · rfl
  · simp only [Function.comp_apply,Pi.add_apply,Pi.sub_apply,id_eq]
    ring

private theorem explicitCutoff_deriv_nonpos {s : ℝ} (hs : 0≤s) : deriv explicitCutoff s≤0 := by
  rw [(explicitCutoff_hasDerivAt s).deriv,tau_one_of_one_le (by linarith : (1:ℝ)≤3+2*s),
    tauSlope_zero_right (by linarith : (1:ℝ)≤3+2*s)]
  nlinarith [tauSlope_nonneg (3-2*s)]

private theorem explicitCutoff_deriv_nonneg {s : ℝ} (hs : s≤0) : 0≤deriv explicitCutoff s := by
  rw [(explicitCutoff_hasDerivAt s).deriv,tau_one_of_one_le (by linarith : (1:ℝ)≤3-2*s),
    tauSlope_zero_right (by linarith : (1:ℝ)≤3-2*s)]
  nlinarith [tauSlope_nonneg (3+2*s)]

private def prefixDelta (s : ℝ) : ℝ := (cutoff s-explicitCutoff s)/4

private theorem prefixDelta_smooth : ContDiff ℝ ∞ prefixDelta :=
  (cutoff_smooth.sub explicitCutoff_smooth).div_const 4

private theorem prefixDelta_zero_inner {s : ℝ} (hs : |s|≤1) : prefixDelta s=0 := by
  rw [prefixDelta,cutoff_one hs,explicitCutoff_one hs]
  norm_num

private theorem prefixDelta_zero_outer {s : ℝ} (hs : 3/2≤|s|) : prefixDelta s=0 := by
  rw [prefixDelta,cutoff_zero hs,explicitCutoff_zero hs]
  norm_num

private theorem prefixDelta_abs_le (s : ℝ) : |prefixDelta s|≤1/4 := by
  apply abs_le.mpr
  unfold prefixDelta
  constructor <;> linarith [cutoff_nonneg s,cutoff_le_one s,
    explicitCutoff_nonneg s,explicitCutoff_le_one s]

private theorem prefixDelta_nonzero_range {s : ℝ} (hs : prefixDelta s≠0) : 1 < |s| ∧ |s| < 3/2 := by
  constructor
  · by_contra h
    exact hs (prefixDelta_zero_inner (le_of_not_gt h))
  · by_contra h
    exact hs (prefixDelta_zero_outer (le_of_not_gt h))

private def prefixChi (y : ℝ) : ℝ :=
  tau ((16*y^2-1)/8)*tau ((4-y^2)/(15/16))

private theorem prefixChi_smooth : ContDiff ℝ ∞ prefixChi := by unfold prefixChi tau; fun_prop
private theorem prefixChi_nonneg (y : ℝ) : 0≤prefixChi y :=
  mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)
private theorem prefixChi_le_one (y : ℝ) : prefixChi y≤1 := by
  have h0 := Real.smoothTransition.nonneg ((4-y^2)/(15/16))
  have h1 := Real.smoothTransition.le_one ((16*y^2-1)/8)
  have h2 := Real.smoothTransition.le_one ((4-y^2)/(15/16))
  unfold prefixChi
  nlinarith

private theorem prefixChi_one {y : ℝ} (hy : 3/4≤|y| ∧ |y|≤7/4) : prefixChi y=1 := by
  have hysq : (9/16:ℝ)≤y^2 ∧ y^2≤49/16 := by
    constructor <;> nlinarith [sq_abs y,abs_nonneg y,hy.1,hy.2]
  rw [prefixChi,tau_one_of_one_le (by nlinarith [hysq.1] : (1:ℝ)≤(16*y^2-1)/8),
    tau_one_of_one_le (by nlinarith [hysq.2] : (1:ℝ)≤(4-y^2)/(15/16))]
  norm_num

private theorem prefixChi_zero_inner {y : ℝ} (hy : |y|≤1/4) : prefixChi y=0 := by
  have hysq : y^2≤1/16 := by nlinarith [sq_abs y,abs_nonneg y]
  rw [prefixChi,tau_zero_of_nonpos (by nlinarith : (16*y^2-1)/8≤0),zero_mul]

private theorem prefixChi_zero_outer {y : ℝ} (hy : 2≤|y|) : prefixChi y=0 := by
  have hysq : (4:ℝ)≤y^2 := by nlinarith [sq_abs y,abs_nonneg y]
  rw [prefixChi,tau_zero_of_nonpos (by nlinarith : (4-y^2)/(15/16)≤0),mul_zero]

private theorem tauSlope_smooth : ContDiff ℝ ∞ tauSlope := by
  have hh : deriv tau=tauSlope := funext tau_deriv
  rw [←hh]
  exact (contDiff_infty_iff_deriv.mp (show ContDiff ℝ ∞ tau from Real.smoothTransition.contDiff)).2

private def prefixField (tx : ℝ × Plane) : Plane :=
  ![0,tauSlope tx.1*prefixDelta (tx.2 0)*prefixChi (tx.2 1)]

private theorem prefixField_smooth : ContDiff ℝ ∞ prefixField := by
  have hx : ContDiff ℝ ∞ (fun tx : ℝ × Plane => tx.2 0) :=
    (contDiff_apply ℝ ℝ 0).comp contDiff_snd
  have hy : ContDiff ℝ ∞ (fun tx : ℝ × Plane => tx.2 1) :=
    (contDiff_apply ℝ ℝ 1).comp contDiff_snd
  apply contDiff_pi.mpr
  intro i
  fin_cases i
  · exact contDiff_const
  · exact ((tauSlope_smooth.comp contDiff_fst).mul (prefixDelta_smooth.comp hx)).mul
      (prefixChi_smooth.comp hy)

private theorem prefixField_zero_of_scalar {tx : ℝ × Plane}
    (h : tauSlope tx.1*prefixDelta (tx.2 0)*prefixChi (tx.2 1)=0) : prefixField tx=0 := by
  ext i
  fin_cases i <;> simp [prefixField,h]

private theorem prefixField_support_bound : Function.support prefixField⊆
    Icc (0:ℝ) 1 ×ˢ Metric.closedBall (0:Plane) 2 := by
  intro tx htx
  have hprod : tauSlope tx.1*prefixDelta (tx.2 0)*prefixChi (tx.2 1)≠0 :=
    fun h => htx (prefixField_zero_of_scalar h)
  have htau : tauSlope tx.1≠0 := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hprod).1).1
  have hδ : prefixDelta (tx.2 0)≠0 := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hprod).1).2
  have hχ : prefixChi (tx.2 1)≠0 := (mul_ne_zero_iff.mp hprod).2
  have htime : tx.1∈Icc (0:ℝ) 1 := by
    constructor
    · by_contra h
      exact htau (tauSlope_zero_left (le_of_not_ge h))
    · by_contra h
      exact htau (tauSlope_zero_right (le_of_not_ge h))
  have hx := prefixDelta_nonzero_range hδ
  have hy : |tx.2 1|<2 := by
    by_contra h
    exact hχ (prefixChi_zero_outer (le_of_not_gt h))
  refine ⟨htime,?_⟩
  rw [Metric.mem_closedBall,dist_zero_right]
  apply (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ)≤2)).mpr
  intro i
  fin_cases i <;> rw [Real.norm_eq_abs]
  · change |tx.2 0|≤2
    linarith [hx.2]
  · change |tx.2 1|≤2
    exact hy.le

private theorem prefixField_tsupport_bound : tsupport prefixField⊆
    Icc (0:ℝ) 1 ×ˢ Metric.closedBall (0:Plane) 2 :=
  closure_minimal prefixField_support_bound (isClosed_Icc.prod Metric.isClosed_closedBall)

private theorem prefixField_compact : HasCompactSupport prefixField :=
  HasCompactSupport.of_support_subset_isCompact
    (isCompact_Icc.prod (isCompact_closedBall (0:Plane) 2)) prefixField_support_bound

private def prefixFlow (t : ℝ) : Plane ≃ₘ⟮𝓘(ℝ,Plane),𝓘(ℝ,Plane)⟯ Plane :=
  ParametricLocalMotion.flowDiffeomorph prefixField prefixField_smooth prefixField_compact t

private theorem prefixFlow_smooth : ContDiff ℝ ∞ (fun tx : ℝ × Plane => prefixFlow tx.1 tx.2) :=
  ParametricLocalMotion.flowDiffeomorph_contDiff prefixField prefixField_smooth prefixField_compact

private theorem prefixInverse_smooth : ContDiff ℝ ∞
    (fun tx : ℝ × Plane => (prefixFlow tx.1).symm tx.2) :=
  ParametricLocalMotion.flowDiffeomorph_inverse_contDiff prefixField prefixField_smooth prefixField_compact

private theorem prefixFlow_zero (x : Plane) : prefixFlow 0 x=x := by
  change normedTimeDependentFlow prefixField prefixField_smooth prefixField_compact 0 x=x
  exact normedTimeDependentFlow_zero _ _ _ x

private def prefixMotion : TauCeti.Diffeotopy 𝓘(ℝ,Plane) ∞ Plane :=
  ParametricLocalMotion.scaledFlowDiffeotopy prefixField prefixField_smooth prefixField_compact 1

private theorem prefixMotion_final (x : Plane) : prefixMotion.final x=prefixFlow 1 x :=
  ParametricLocalMotion.scaledFlowDiffeotopy_final _ _ _ 1 x

private def prefixSpace : Set Plane := normedTimeFlowSupport prefixField

private theorem prefixSpace_compact : IsCompact prefixSpace :=
  normedTimeFlowSupport_isCompact prefixField prefixField_compact

private theorem prefixSpace_bound : prefixSpace⊆Metric.closedBall (0:Plane) 2 := by
  rintro x ⟨tx,htx,rfl⟩
  exact (prefixField_tsupport_bound htx).2

private theorem prefixFlow_fixed {x : Plane} (hx : x∉prefixSpace) (t : ℝ) : prefixFlow t x=x :=
  normedTimeDependentFlow_eq_self prefixField prefixField_smooth prefixField_compact hx t

private theorem prefixInverse_fixed {x : Plane} (hx : x∉prefixSpace) (t : ℝ) : (prefixFlow t).symm x=x := by
  calc
    (prefixFlow t).symm x=(prefixFlow t).symm (prefixFlow t x) := by rw [prefixFlow_fixed hx t]
    _=x := (prefixFlow t).symm_apply_apply x

private theorem prefixSpace_coordinate_bound {x : Plane} (hx : x∈prefixSpace) : x 0^2+x 1^2≤8 := by
  have hnorm := prefixSpace_bound hx
  rw [Metric.mem_closedBall,dist_zero_right] at hnorm
  have hcoords := (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ)≤2)).mp hnorm
  have h0 := hcoords 0
  have h1 := hcoords 1
  rw [Real.norm_eq_abs] at h0 h1
  nlinarith [sq_abs (x 0),sq_abs (x 1),abs_nonneg (x 0),abs_nonneg (x 1)]

private theorem prefixSpace_modelDisk : prefixSpace⊆modelDisk := by
  intro x hx
  change x 0^2+x 1^2<25
  linarith [prefixSpace_coordinate_bound hx]

private theorem prefixFlow_fixed_outside_modelDisk {x : Plane} (hx : x∉modelDisk) (t : ℝ) :
    prefixFlow t x=x := prefixFlow_fixed (fun h => hx (prefixSpace_modelDisk h)) t

private def coordinateK16 : Set Plane := {x | x 0^2+x 1^2≤16^2}

private theorem prefixSpace_coordinateK16 : prefixSpace⊆coordinateK16 := by
  intro x hx
  change x 0^2+x 1^2≤(16:ℝ)^2
  linarith [prefixSpace_coordinate_bound hx]

private theorem prefixFlow_fixed_outside_K16 {x : Plane} (hx : x∉coordinateK16) (t : ℝ) :
    prefixFlow t x=x := prefixFlow_fixed (fun h => hx (prefixSpace_coordinateK16 h)) t

private theorem prefixFlow_native : ContMDiff (𝓘(ℝ,ℝ).prod 𝓘(ℝ,Plane)) 𝓘(ℝ,Plane) ∞
    (fun tx : ℝ × Plane => prefixFlow tx.1 tx.2) := by
  have hp : ContMDiff (𝓘(ℝ,ℝ).prod 𝓘(ℝ,Plane)) 𝓘(ℝ,ℝ × Plane) ∞
      (fun tx : ℝ × Plane => (tx.1,tx.2)) :=
    (contMDiff_prod_module_iff _).mpr ⟨contMDiff_fst,contMDiff_snd⟩
  exact prefixFlow_smooth.comp_contMDiff hp

private theorem prefixInverse_native : ContMDiff (𝓘(ℝ,ℝ).prod 𝓘(ℝ,Plane)) 𝓘(ℝ,Plane) ∞
    (fun tx : ℝ × Plane => (prefixFlow tx.1).symm tx.2) := by
  have hp : ContMDiff (𝓘(ℝ,ℝ).prod 𝓘(ℝ,Plane)) 𝓘(ℝ,ℝ × Plane) ∞
      (fun tx : ℝ × Plane => (tx.1,tx.2)) :=
    (contMDiff_prod_module_iff _).mpr ⟨contMDiff_fst,contMDiff_snd⟩
  exact prefixInverse_smooth.comp_contMDiff hp

private def prefixTrajectory (s t : ℝ) : Plane := ![s,s-cutoff s/4+tau t*prefixDelta s]

private theorem prefixTrajectory_initial (s : ℝ) : prefixTrajectory s 0=![s,s-cutoff s/4] := by
  simp [prefixTrajectory,tau_zero_of_nonpos (by norm_num : (0:ℝ)≤0)]

private theorem prefixTrajectory_final (s : ℝ) : prefixTrajectory s 1=![s,s-explicitCutoff s/4] := by
  ext i
  fin_cases i
  · rfl
  · change s-cutoff s/4+tau 1*prefixDelta s=s-explicitCutoff s/4
    rw [tau_one_of_one_le (by norm_num : (1:ℝ)≤1)]
    unfold prefixDelta
    ring

private theorem prefixTrajectory_chi {s : ℝ} (hδ : prefixDelta s≠0) (t : ℝ) :
    prefixChi (prefixTrajectory s t 1)=1 := by
  have hs := prefixDelta_nonzero_range hδ
  let β : ℝ := (1-tau t)*cutoff s+tau t*explicitCutoff s
  have hτ0 := Real.smoothTransition.nonneg t
  have hτ1 := Real.smoothTransition.le_one t
  have hβ0 : 0≤β := by
    exact add_nonneg (mul_nonneg (by linarith) (cutoff_nonneg s))
      (mul_nonneg hτ0 (explicitCutoff_nonneg s))
  have hβ1 : β≤1 := by
    have h1 := mul_le_mul_of_nonneg_left (cutoff_le_one s) (show 0≤1-tau t by linarith)
    have h2 := mul_le_mul_of_nonneg_left (explicitCutoff_le_one s) hτ0
    dsimp [β]
    nlinarith
  have hy : prefixTrajectory s t 1=s-β/4 := by
    change s-cutoff s/4+tau t*prefixDelta s=s-β/4
    unfold prefixDelta β
    ring
  apply prefixChi_one
  rw [hy]
  by_cases hp : 0≤s
  · have hs0 : 1<s := by simpa only [abs_of_nonneg hp] using hs.1
    have hs1 : s<3/2 := by simpa only [abs_of_nonneg hp] using hs.2
    have hy0 : 0≤s-β/4 := by linarith
    rw [abs_of_nonneg hy0]
    constructor <;> linarith
  · have hsneg : s<0 := lt_of_not_ge hp
    have hs0 : 1< -s := by simpa only [abs_of_neg hsneg] using hs.1
    have hs1 : -s<3/2 := by simpa only [abs_of_neg hsneg] using hs.2
    have hyneg : s-β/4<0 := by linarith
    rw [abs_of_neg hyneg]
    constructor <;> linarith

private theorem prefixTrajectory_hasDerivAt (s t : ℝ) : HasDerivAt (prefixTrajectory s)
    ![0,tauSlope t*prefixDelta s] t := by
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i
  · change HasDerivAt (fun _ : ℝ => s) 0 t
    exact hasDerivAt_const t s
  · change HasDerivAt (fun u : ℝ => s-cutoff s/4+tau u*prefixDelta s) (tauSlope t*prefixDelta s) t
    exact ((tau_hasDerivAt t).mul_const (prefixDelta s)).const_add (s-cutoff s/4)

private theorem prefixTrajectory_ODE (s t : ℝ) : HasDerivAt (prefixTrajectory s)
    (prefixField (t,prefixTrajectory s t)) t := by
  convert prefixTrajectory_hasDerivAt s t using 1
  ext i
  fin_cases i
  · rfl
  · change tauSlope t*prefixDelta s*prefixChi (prefixTrajectory s t 1)=tauSlope t*prefixDelta s
    by_cases hδ : prefixDelta s=0
    · rw [hδ]
      ring
    · rw [prefixTrajectory_chi hδ t,mul_one]

private theorem prefixFlow_diagonal (s t : ℝ) :
    prefixFlow t ![s,s-cutoff s/4]=prefixTrajectory s t :=
  normedTimeDependentFlow_eq_solution prefixField prefixField_smooth prefixField_compact
    (prefixTrajectory_ODE s) (prefixTrajectory_initial s) t

private theorem prefixFlow_horizontal (s t : ℝ) : prefixFlow t ![s,0]=![s,0] := by
  apply normedTimeDependentFlow_eq_solution prefixField prefixField_smooth prefixField_compact
    (γ := fun _ => ![s,0])
  · intro u
    have hz : prefixField (u,![s,0])=0 := by
      apply prefixField_zero_of_scalar
      change tauSlope u*prefixDelta s*prefixChi 0=0
      rw [prefixChi_zero_inner (by norm_num : |(0:ℝ)|≤1/4),mul_zero]
    rw [hz]
    exact hasDerivAt_const u _
  · rfl

private theorem prefixFlow_vertical (s t : ℝ) : prefixFlow t ![0,s]=![0,s] := by
  apply normedTimeDependentFlow_eq_solution prefixField prefixField_smooth prefixField_compact
    (γ := fun _ => ![0,s])
  · intro u
    have hz : prefixField (u,![0,s])=0 := by
      apply prefixField_zero_of_scalar
      change tauSlope u*prefixDelta 0*prefixChi s=0
      rw [prefixDelta_zero_inner (by norm_num : |(0:ℝ)|≤1),mul_zero,zero_mul]
    rw [hz]
    exact hasDerivAt_const u _
  · rfl

private def explicitBefore (i : Fin 3) (s : ℝ) : Plane :=
  if i=0 then ![s,0] else if i=1 then ![0,s] else ![s,s-explicitCutoff s/4]

private theorem prefix_before (i : Fin 3) (s : ℝ) :
    prefixFlow 1 (riiiTemplate beforeTime i s)=explicitBefore i s := by
  fin_cases i
  · simpa [riiiTemplate,explicitBefore] using prefixFlow_horizontal s 1
  · simpa [riiiTemplate,explicitBefore] using prefixFlow_vertical s 1
  · have hi : riiiTemplate beforeTime (2:Fin 3) s=![s,s-cutoff s/4] := by
      ext j
      fin_cases j
      · rfl
      · change s+(-(1/4:ℝ))*cutoff s=s-cutoff s/4
        ring
    change prefixFlow 1 (riiiTemplate beforeTime (2:Fin 3) s)=explicitBefore (2:Fin 3) s
    rw [hi,prefixFlow_diagonal,prefixTrajectory_final]
    simp [explicitBefore]

private theorem prefixFlow_modelDisk (t : ℝ) : prefixFlow t '' modelDisk=modelDisk := by
  apply Set.Subset.antisymm
  · rintro y ⟨x,hx,rfl⟩
    by_contra hy
    have heq := (prefixFlow t).injective (prefixFlow_fixed_outside_modelDisk hy t)
    rw [heq] at hy
    exact hy hx
  · intro y hy
    refine ⟨(prefixFlow t).symm y,?_,(prefixFlow t).apply_symm_apply y⟩
    by_contra hx
    have heq : (prefixFlow t).symm y=y :=
      (prefixFlow_fixed_outside_modelDisk hx t).symm.trans ((prefixFlow t).apply_symm_apply y)
    rw [heq] at hx
    exact hx hy

private theorem prefixFlow_K16 (t : ℝ) : prefixFlow t '' coordinateK16=coordinateK16 := by
  apply Set.Subset.antisymm
  · rintro y ⟨x,hx,rfl⟩
    by_contra hy
    have heq := (prefixFlow t).injective (prefixFlow_fixed_outside_K16 hy t)
    rw [heq] at hy
    exact hy hx
  · intro y hy
    refine ⟨(prefixFlow t).symm y,?_,(prefixFlow t).apply_symm_apply y⟩
    by_contra hx
    have heq : (prefixFlow t).symm y=y :=
      (prefixFlow_fixed_outside_K16 hx t).symm.trans ((prefixFlow t).apply_symm_apply y)
    rw [heq] at hx
    exact hx hy

private def planeBasis (i : Fin 2) : Plane := if i=0 then ![1,0] else ![0,1]
private def orderedDet (A : Plane →L[ℝ] Plane) : ℝ :=
  (A (planeBasis 0) 0)*(A (planeBasis 1) 1)-(A (planeBasis 1) 0)*(A (planeBasis 0) 1)

private theorem plane_decomposition (x : Plane) : x=x 0 • planeBasis 0+x 1 • planeBasis 1 := by
  ext i
  fin_cases i <;> simp [planeBasis]

private theorem plane_linear (A : Plane →L[ℝ] Plane) (x : Plane) :
    A x=x 0 • A (planeBasis 0)+x 1 • A (planeBasis 1) := by
  conv_lhs => rw [plane_decomposition x]
  rw [map_add,map_smul,map_smul]

private theorem orderedDet_ne_zero_of_injective (A : Plane →L[ℝ] Plane) (hA : Injective A) :
    orderedDet A≠0 := by
  intro hz
  let v : Plane := ![-A (planeBasis 1) 0,A (planeBasis 0) 0]
  have hv : A v=0 := by
    rw [plane_linear A v]
    ext i
    fin_cases i
    · change -A (planeBasis 1) 0*A (planeBasis 0) 0+A (planeBasis 0) 0*A (planeBasis 1) 0=0
      ring
    · change -A (planeBasis 1) 0*A (planeBasis 0) 1+A (planeBasis 0) 0*A (planeBasis 1) 1=0
      unfold orderedDet at hz
      linarith
  have hv0 : v=0 := hA (hv.trans A.map_zero.symm)
  have h10 : A (planeBasis 1) 0=0 := by have h := congrFun hv0 0; change -A (planeBasis 1) 0=0 at h; linarith
  have h00 : A (planeBasis 0) 0=0 := by have h := congrFun hv0 1; exact h
  let w : Plane := ![-A (planeBasis 1) 1,A (planeBasis 0) 1]
  have hw : A w=0 := by
    rw [plane_linear A w]
    ext i
    fin_cases i
    · change -A (planeBasis 1) 1*A (planeBasis 0) 0+A (planeBasis 0) 1*A (planeBasis 1) 0=0
      rw [h00,h10]
      ring
    · change -A (planeBasis 1) 1*A (planeBasis 0) 1+A (planeBasis 0) 1*A (planeBasis 1) 1=0
      ring
  have hw0 : w=0 := hA (hw.trans A.map_zero.symm)
  have h01 : A (planeBasis 0) 1=0 := by have h := congrFun hw0 1; exact h
  have hAe0 : A (planeBasis 0)=0 := by
    ext i
    fin_cases i
    · exact h00
    · exact h01
  have hbase := hA (hAe0.trans A.map_zero.symm)
  have h := congrFun hbase 0
  norm_num [planeBasis] at h

private theorem prefixDifferential_injective (t : ℝ) (x : Plane) :
    Injective (fderiv ℝ (prefixFlow t) x) := by
  have hf : ContDiff ℝ ∞ (prefixFlow t) := (prefixFlow t).contMDiff.contDiff
  have hg : ContDiff ℝ ∞ (prefixFlow t).symm := (prefixFlow t).symm.contMDiff.contDiff
  have hd := ((hg.differentiable (by simp) (prefixFlow t x)).hasFDerivAt).comp x
    ((hf.differentiable (by simp) x).hasFDerivAt)
  have heq : (prefixFlow t).symm ∘ prefixFlow t=id := funext (prefixFlow t).symm_apply_apply
  have hid : (fderiv ℝ (prefixFlow t).symm (prefixFlow t x)).comp (fderiv ℝ (prefixFlow t) x)=
      ContinuousLinearMap.id ℝ Plane := by simpa only [heq,fderiv_id] using hd.fderiv.symm
  intro u v huv
  have h := congrArg (fderiv ℝ (prefixFlow t).symm (prefixFlow t x)) huv
  change ((fderiv ℝ (prefixFlow t).symm (prefixFlow t x)).comp (fderiv ℝ (prefixFlow t) x)) u=
    ((fderiv ℝ (prefixFlow t).symm (prefixFlow t x)).comp (fderiv ℝ (prefixFlow t) x)) v at h
  rw [hid] at h
  exact h

private def prefixJacobian (t : ℝ) (x : Plane) : ℝ := orderedDet (fderiv ℝ (prefixFlow t) x)

private theorem prefixDifferential_column (t : ℝ) (x : Plane) (i : Fin 2) :
    fderiv ℝ (prefixFlow t) x (planeBasis i)=
      fderiv ℝ (fun tx : ℝ × Plane => prefixFlow tx.1 tx.2) (t,x) (0,planeBasis i) := by
  have h := ((prefixFlow_smooth.differentiable (by simp) (t,x)).hasFDerivAt).comp x
    ((hasFDerivAt_const t x).prodMk (hasFDerivAt_id x))
  change fderiv ℝ ((fun tx : ℝ × Plane => prefixFlow tx.1 tx.2) ∘ Prod.mk t) x (planeBasis i)=
    fderiv ℝ (fun tx : ℝ × Plane => prefixFlow tx.1 tx.2) (t,x) (0,planeBasis i)
  rw [h.fderiv]
  rfl

private theorem prefixJacobian_continuous (x : Plane) : Continuous (fun t : ℝ => prefixJacobian t x) := by
  have hdf := (prefixFlow_smooth.continuous_fderiv (by simp)).comp
    (continuous_id.prodMk (continuous_const : Continuous (fun _ : ℝ => x)))
  have hc0 := hdf.clm_apply (continuous_const : Continuous (fun _ : ℝ => ((0:ℝ),planeBasis 0)))
  have hc1 := hdf.clm_apply (continuous_const : Continuous (fun _ : ℝ => ((0:ℝ),planeBasis 1)))
  have heq : (fun t : ℝ => prefixJacobian t x)=(fun t : ℝ =>
      (fderiv ℝ (fun tx : ℝ × Plane => prefixFlow tx.1 tx.2) (t,x) (0,planeBasis 0) 0)*
        (fderiv ℝ (fun tx : ℝ × Plane => prefixFlow tx.1 tx.2) (t,x) (0,planeBasis 1) 1)-
      (fderiv ℝ (fun tx : ℝ × Plane => prefixFlow tx.1 tx.2) (t,x) (0,planeBasis 1) 0)*
        (fderiv ℝ (fun tx : ℝ × Plane => prefixFlow tx.1 tx.2) (t,x) (0,planeBasis 0) 1)) := by
    funext t
    unfold prefixJacobian orderedDet
    rw [prefixDifferential_column,prefixDifferential_column]
  rw [heq]
  exact (((continuous_apply 0).comp hc0).mul ((continuous_apply 1).comp hc1)).sub
    (((continuous_apply 0).comp hc1).mul ((continuous_apply 1).comp hc0))

private theorem prefixJacobian_zero (x : Plane) : prefixJacobian 0 x=1 := by
  have hf : (prefixFlow 0 : Plane→Plane)=id := funext prefixFlow_zero
  unfold prefixJacobian
  rw [hf,fderiv_id]
  norm_num [orderedDet,planeBasis]

private theorem continuous_nonzero_pos_of_zero_one {f : ℝ→ℝ} (hf : Continuous f)
    (hne : ∀ t,f t≠0) (hzero : f 0=1) (t : ℝ) : 0<f t := by
  by_contra hpos
  have hft : f t≤0 := le_of_not_gt hpos
  have hval : (0:ℝ)∈Icc (f t) (f 0) := ⟨hft,by rw [hzero]; norm_num⟩
  rcases le_total (0:ℝ) t with ht|ht
  · rcases intermediate_value_Icc' ht hf.continuousOn hval with ⟨s,_,hs⟩
    exact hne s hs
  · rcases intermediate_value_Icc ht hf.continuousOn hval with ⟨s,_,hs⟩
    exact hne s hs

private theorem prefixJacobian_pos (t : ℝ) (x : Plane) : 0<prefixJacobian t x :=
  continuous_nonzero_pos_of_zero_one (prefixJacobian_continuous x)
    (fun s => orderedDet_ne_zero_of_injective _ (prefixDifferential_injective s x))
    (prefixJacobian_zero x) t

private def explicitTheta (s : ℝ) : ℝ := (1/4)*explicitCutoff s-s

private theorem explicitTheta_smooth : ContDiff ℝ ∞ explicitTheta :=
  (contDiff_const.mul explicitCutoff_smooth).sub contDiff_id

private theorem explicitTheta_central {s : ℝ} (hs : |s|≤1) : explicitTheta s=1/4-s := by
  rw [explicitTheta,explicitCutoff_one hs,mul_one]

private theorem explicitTheta_tails {s : ℝ} (hs : 3/2≤|s|) : explicitTheta s=-s := by
  rw [explicitTheta,explicitCutoff_zero hs]
  ring

private theorem explicitTheta_hasDerivAt (s : ℝ) : HasDerivAt explicitTheta
    ((1/4)*deriv explicitCutoff s-1) s :=
  (((explicitCutoff_smooth.differentiable (by simp) s).hasDerivAt).const_mul (1/4)).sub
    (hasDerivAt_id s)

private theorem explicitTheta_deriv_posside {s : ℝ} (hs : 0≤s) : deriv explicitTheta s≤ -1 := by
  rw [(explicitTheta_hasDerivAt s).deriv]
  linarith [explicitCutoff_deriv_nonpos hs]

private theorem explicitTheta_deriv_negside {s : ℝ} (hs : s≤0) : -1≤deriv explicitTheta s := by
  rw [(explicitTheta_hasDerivAt s).deriv]
  linarith [explicitCutoff_deriv_nonneg hs]

private theorem explicitTheta_deriv_central {s : ℝ} (hs : |s|≤1) : deriv explicitTheta s= -1 := by
  have hd : deriv explicitCutoff s=0 := by
    have h := deriv_eq_of_eqOn_closed (by norm_num : (-1:ℝ)<1) explicitCutoff_smooth
      (contDiff_const : ContDiff ℝ ∞ (fun _ : ℝ => (1:ℝ)))
      (fun t ht => explicitCutoff_one (abs_le.mpr ht)) (abs_le.mp hs)
    simpa only [deriv_const] using h
  rw [(explicitTheta_hasDerivAt s).deriv,hd]
  norm_num

private theorem explicitTheta_negative_range {s : ℝ} (hs : s∈Icc (-11:ℝ) 0) :
    explicitTheta s∈Icc (1/4:ℝ) 11 := by
  have h0 := explicitCutoff_nonneg s
  have h1 := explicitCutoff_le_one s
  constructor
  · by_cases hnear : -1≤s
    · rw [explicitTheta_central (abs_le.mpr ⟨by linarith,by linarith [hs.2]⟩)]
      linarith [hs.2]
    · unfold explicitTheta
      nlinarith
  · by_cases htail : 3/2≤|s|
    · rw [explicitTheta_tails htail]
      linarith [hs.1]
    · have hsmall : |s|≤3/2 := le_of_not_ge htail
      have hneg : -(3/2:ℝ)≤s := by linarith [(abs_le.mp hsmall).1]
      unfold explicitTheta
      nlinarith

private theorem explicitTheta_positive_range {s : ℝ} (hs : s∈Icc (1/4:ℝ) 11) :
    explicitTheta s∈Icc (-11:ℝ) 0 := by
  have h0 := explicitCutoff_nonneg s
  have h1 := explicitCutoff_le_one s
  unfold explicitTheta
  constructor <;> nlinarith [hs.1,hs.2]

private theorem q_negative_uniform {s : ℝ} (hs : s∈Icc (-11:ℝ) 0) : |q s|≤1419/10240 := by
  have hb := q_negative_value_bound hs
  have hab : |s|≤11 := abs_le.mpr ⟨hs.1,by linarith [hs.2]⟩
  have h := mul_le_mul_of_nonneg_left hab (by norm_num [cneg] : 0≤cneg)
  exact hb.trans (by norm_num [cneg] at h ⊢; exact h)

private def Um (s : ℝ) : ℝ := q s+q (explicitTheta s)
private def Rm (s : ℝ) : ℝ := (q s-q (explicitTheta s))/Um s

private theorem Um_smooth : ContDiff ℝ ∞ Um := q_smooth.add (q_smooth.comp explicitTheta_smooth)

private theorem Um_pos {s : ℝ} (hs : s∈Icc (-11:ℝ) 11) : 0<Um s := by
  by_cases hneg : s<0
  · have ha := q_negative_uniform (s:=s) ⟨hs.1,hneg.le⟩
    have hd := q_positive_value_lower (s:=explicitTheta s) (explicitTheta_negative_range ⟨hs.1,hneg.le⟩).1
    unfold Um
    linarith [(abs_le.mp ha).1]
  by_cases hpos : 1/4<s
  · have ha := q_positive_value_lower (s:=s) hpos.le
    have hd := q_negative_uniform (explicitTheta_positive_range ⟨hpos.le,hs.2⟩)
    unfold Um
    linarith [(abs_le.mp hd).1]
  have hc : s∈Icc (0:ℝ) (1/4) := ⟨le_of_not_gt hneg,le_of_not_gt hpos⟩
  have ht : explicitTheta s=1/4-s := explicitTheta_central (abs_le.mpr ⟨by linarith [hc.1],by linarith [hc.2]⟩)
  have ha : 0≤q s := by have h := q_strictMono.monotone hc.1; simpa only [q_zero] using h
  have hd : 0≤q (explicitTheta s) := by
    have h := q_strictMono.monotone (show 0≤explicitTheta s by rw [ht]; linarith [hc.2])
    simpa only [q_zero] using h
  by_cases hz : s=0
  · subst s
    unfold Um
    rw [q_zero,zero_add,explicitTheta_central (by norm_num : |(0:ℝ)|≤1),sub_zero]
    have h := q_strictMono (show (0:ℝ)<1/4 by norm_num)
    simpa only [q_zero] using h
  · have h := q_strictMono (show 0<s from lt_of_le_of_ne hc.1 (Ne.symm hz))
    rw [q_zero] at h
    change 0<q s+q (explicitTheta s)
    exact add_pos_of_pos_of_nonneg h hd

private theorem q_mixed_product_bound {n p : ℝ} (hn : n∈Icc (-11:ℝ) 0)
    (hp : p∈Icc (1/4:ℝ) 11) (hcase : |n|≤2 ∨ 2≤p) :
    |q n| *deriv q p<57/800 := by
  have hd : 0≤deriv q p := (q_deriv_pos p).le
  rcases hcase with hsmall|hfar
  · have hnq := q_negative_value_bound hn
    have hmul := mul_le_mul_of_nonneg_left hsmall (by norm_num [cneg] : 0≤cneg)
    have hA : |q n|≤13/500 := by norm_num [cneg] at hnq hmul ⊢; linarith
    have hD := q_positive_deriv_rational hp
    have hprod := mul_le_mul hA hD hd (by norm_num : (0:ℝ)≤13/500)
    norm_num at hprod ⊢
    linarith
  · have hA := q_negative_uniform hn
    have hD := q_far_positive_deriv_rational ⟨hfar,hp.2⟩
    have hprod := mul_le_mul hA hD hd (by norm_num : (0:ℝ)≤1419/10240)
    norm_num at hprod ⊢
    linarith

private theorem Rm_numerator_pos {s : ℝ} (hs : s∈Icc (-11:ℝ) 11) :
    0<deriv q s*q (explicitTheta s)-q s*(deriv q (explicitTheta s)*deriv explicitTheta s) := by
  by_cases hneg : s<0
  · have hn : s∈Icc (-11:ℝ) 0 := ⟨hs.1,hneg.le⟩
    have hp := explicitTheta_negative_range hn
    have hA : q s<0 := by have h := q_strictMono hneg; simpa only [q_zero] using h
    have hD := q_positive_value_lower hp.1
    have hA' := (q_negative_deriv_bounds hn).1
    have hD' := q_deriv_pos (explicitTheta s)
    have hθ := explicitTheta_deriv_negside hneg.le
    have hdp : -deriv q (explicitTheta s)≤deriv q (explicitTheta s)*deriv explicitTheta s := by
      have h := mul_le_mul_of_nonneg_left hθ hD'.le
      nlinarith
    have hmul := mul_le_mul_of_nonpos_left hdp hA.le
    have hc : |s|≤2 ∨ 2≤explicitTheta s := by
      by_cases hh : |s|≤2
      · exact Or.inl hh
      · right
        rw [explicitTheta_tails (by linarith : 3/2≤|s|)]
        rw [abs_of_neg hneg] at hh
        linarith
    have hbad := q_mixed_product_bound hn hp hc
    rw [abs_of_neg hA] at hbad
    have hgood := mul_lt_mul_of_pos_left hD (by norm_num : (0:ℝ)<1/80)
    have hgood' := mul_le_mul_of_nonneg_right hA' (by linarith : 0≤q (explicitTheta s))
    nlinarith
  by_cases hpos : 1/4<s
  · have hp : s∈Icc (1/4:ℝ) 11 := ⟨hpos.le,hs.2⟩
    have hn := explicitTheta_positive_range hp
    have hθneg : explicitTheta s<0 := by
      unfold explicitTheta
      linarith [explicitCutoff_le_one s]
    have hD : q (explicitTheta s)<0 := by
      have h := q_strictMono hθneg
      simpa only [q_zero] using h
    have hA := q_positive_value_lower hp.1
    have hD' := (q_negative_deriv_bounds hn).1
    have hθ := explicitTheta_deriv_posside (by linarith : 0≤s)
    have hdq := q_deriv_pos (explicitTheta s)
    have hdp : deriv q (explicitTheta s)*deriv explicitTheta s≤ -deriv q (explicitTheta s) := by
      have h := mul_le_mul_of_nonneg_left hθ hdq.le
      nlinarith
    have hc : |explicitTheta s|≤2 ∨ 2≤s := by
      by_cases hh : s≤2
      · left
        rw [abs_of_neg hθneg]
        unfold explicitTheta
        linarith [explicitCutoff_nonneg s]
      · exact Or.inr (le_of_not_ge hh)
    have hbad := q_mixed_product_bound hn hp hc
    rw [abs_of_neg hD] at hbad
    have hstrong := mul_lt_mul_of_pos_right hA (by norm_num : (0:ℝ)<1/80)
    have hgood := mul_le_mul_of_nonneg_left
      (show (1/80:ℝ)≤ -(deriv q (explicitTheta s)*deriv explicitTheta s) by linarith)
      (show 0≤q s by linarith)
    nlinarith
  have hc : s∈Icc (0:ℝ) (1/4) := ⟨le_of_not_gt hneg,le_of_not_gt hpos⟩
  have ht : explicitTheta s=1/4-s := explicitTheta_central
    (abs_le.mpr ⟨by linarith [hc.1],by linarith [hc.2]⟩)
  have hA : 0≤q s := by have h := q_strictMono.monotone hc.1; simpa only [q_zero] using h
  have hD : 0≤q (explicitTheta s) := by
    have h := q_strictMono.monotone (show 0≤explicitTheta s by rw [ht]; linarith [hc.2])
    simpa only [q_zero] using h
  have hA' := q_deriv_pos s
  have hD' := q_deriv_pos (explicitTheta s)
  have hθ := explicitTheta_deriv_central (s:=s)
    (abs_le.mpr ⟨by linarith [hc.1],by linarith [hc.2]⟩)
  rw [hθ]
  have hU := Um_pos hs
  change 0<q s+q (explicitTheta s) at hU
  by_cases hAa : 0<q s
  · have hgood := mul_pos hAa hD'
    have hnonneg := mul_nonneg hA'.le hD
    nlinarith
  · have hDpos : 0<q (explicitTheta s) := by linarith
    have hgood := mul_pos hA' hDpos
    have hnonneg := mul_nonneg hA hD'.le
    nlinarith

private theorem Rm_hasDerivAt {s : ℝ} (hs : s∈Icc (-11:ℝ) 11) : HasDerivAt Rm
    (2*(deriv q s*q (explicitTheta s)-q s*(deriv q (explicitTheta s)*deriv explicitTheta s))/(Um s)^2) s := by
  have ha := (q_smooth.differentiable (by simp) s).hasDerivAt
  have hd := ((q_smooth.differentiable (by simp) (explicitTheta s)).hasDerivAt).comp
    (h := explicitTheta) s ((explicitTheta_smooth.differentiable (by simp) s).hasDerivAt)
  convert (ha.sub hd).fun_div (ha.add hd) (Um_pos hs).ne' using 1
  · rfl
  · simp only [Function.comp_apply,Pi.sub_apply,Pi.add_apply]
    unfold Um
    ring

private theorem Rm_deriv_pos {s : ℝ} (hs : s∈Icc (-11:ℝ) 11) : 0<deriv Rm s := by
  rw [(Rm_hasDerivAt hs).deriv]
  exact div_pos (mul_pos (by norm_num) (Rm_numerator_pos hs)) (sq_pos_of_pos (Um_pos hs))

private theorem Rm_contDiffOn : ContDiffOn ℝ ∞ Rm (Icc (-11:ℝ) 11) :=
  (q_smooth.sub (q_smooth.comp explicitTheta_smooth)).contDiffOn.div Um_smooth.contDiffOn
    (fun _s hs => (Um_pos hs).ne')

private theorem Rm_strictMonoOn : StrictMonoOn Rm (Icc (-11:ℝ) 11) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _) Rm_contDiffOn.continuousOn
  exact fun s hs => Rm_deriv_pos (interior_subset hs)

private theorem Rm_zero : Rm 0= -1 := by
  have hq : q (1/4:ℝ)≠0 := by have h := q_positive_value_lower (s:=(1/4:ℝ)) (by norm_num); linarith
  unfold Rm Um
  rw [q_zero,explicitTheta_central (by norm_num : |(0:ℝ)|≤1),sub_zero,zero_add,zero_sub]
  exact neg_div_self hq

private theorem Rm_quarter : Rm (1/4:ℝ)=1 := by
  have hq : q (1/4:ℝ)≠0 := by have h := q_positive_value_lower (s:=(1/4:ℝ)) (by norm_num); linarith
  unfold Rm Um
  rw [explicitTheta_central (by norm_num : |(1/4:ℝ)|≤1),sub_self,q_zero,sub_zero,add_zero,div_self hq]

private theorem Nq_explicitDiagonal {s : ℝ} (hs : s∈Icc (-11:ℝ) 11) :
    Nq ![s,s-explicitCutoff s/4]=![Um s,Um s*Rm s] := by
  have ht : -(s-explicitCutoff s/4)=explicitTheta s := by unfold explicitTheta; ring
  ext i
  fin_cases i
  · change q s+q (-(s-explicitCutoff s/4))=Um s
    rw [ht]
    rfl
  · change q s-q (-(s-explicitCutoff s/4))=Um s*Rm s
    rw [ht]
    unfold Rm
    rw [mul_div_cancel₀ _ (Um_pos hs).ne']

private def radialInner : ℝ := 121/320
private def radialOuter : ℝ := 123/320
private def radialCutoff (y : ℝ) : ℝ :=
  tau ((radialOuter^2-y^2)/(radialOuter^2-radialInner^2))

private theorem radial_radii : 0<radialInner ∧ 3/8<radialInner ∧
    radialInner<radialOuter ∧ radialOuter<Ystar := by norm_num [radialInner,radialOuter,Ystar]

private theorem radialCutoff_smooth : ContDiff ℝ ∞ radialCutoff := by unfold radialCutoff tau; fun_prop
private theorem radialCutoff_nonneg (y : ℝ) : 0≤radialCutoff y := Real.smoothTransition.nonneg _
private theorem radialCutoff_le_one (y : ℝ) : radialCutoff y≤1 := Real.smoothTransition.le_one _

private theorem radialCutoff_one {y : ℝ} (hy : |y|≤radialInner) : radialCutoff y=1 := by
  have hsq : y^2≤radialInner^2 := by nlinarith [sq_abs y,abs_nonneg y,radial_radii.1]
  have hd : 0<radialOuter^2-radialInner^2 := by norm_num [radialInner,radialOuter]
  rw [radialCutoff,tau_one_of_one_le ((one_le_div hd).mpr (by linarith))]

private theorem radialCutoff_zero {y : ℝ} (hy : radialOuter≤|y|) : radialCutoff y=0 := by
  have hsq : radialOuter^2≤y^2 := by nlinarith [sq_abs y,abs_nonneg y,radial_radii.2.2.1,radial_radii.1]
  have hd : 0≤radialOuter^2-radialInner^2 := by norm_num [radialInner,radialOuter]
  rw [radialCutoff,tau_zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hd)]

private def radialFactor (y : ℝ) : ℝ := (physicalH y-y*deriv physicalH y)/(physicalH y)^2
private def radialDensity (y : ℝ) : ℝ := radialCutoff y*radialFactor y+(1-radialCutoff y)

private theorem radialFactor_smoothAt {y : ℝ} (hy : |y|≤Ystar) : ContDiffAt ℝ ∞ radialFactor y := by
  have hH := physicalH_between hy
  have hd : ContDiff ℝ ∞ (deriv physicalH) := (contDiff_infty_iff_deriv.mp physicalH_smooth).2
  exact (physicalH_smooth.sub (contDiff_id.mul hd)).contDiffAt.div
    (physicalH_smooth.pow 2).contDiffAt (pow_ne_zero _ (show physicalH y≠0 by linarith [hH.1]))

private theorem radialDensity_zero_tail {y : ℝ} (hy : radialOuter≤|y|) : radialDensity y=1 := by
  simp [radialDensity,radialCutoff_zero hy]

private theorem radialDensity_smooth : ContDiff ℝ ∞ radialDensity := by
  apply contDiff_iff_contDiffAt.mpr
  intro y
  by_cases hy : |y|<Ystar
  · exact (radialCutoff_smooth.contDiffAt.mul (radialFactor_smoothAt hy.le)).add
      (contDiffAt_const.sub radialCutoff_smooth.contDiffAt)
  · have hbound : radialOuter < |y| := radial_radii.2.2.2.trans_le (le_of_not_gt hy)
    have ho : IsOpen {z : ℝ | radialOuter < |z|} := isOpen_lt continuous_const continuous_abs
    have hev : ∀ᶠ z in 𝓝 y,radialOuter < |z| := ho.mem_nhds hbound
    apply (contDiffAt_const : ContDiffAt ℝ ∞ (fun _ : ℝ => (1:ℝ)) y).congr_of_eventuallyEq
    filter_upwards [hev] with z hz
    exact radialDensity_zero_tail hz.le

private theorem radialDensity_pos (y : ℝ) : 0<radialDensity y := by
  have h0 := radialCutoff_nonneg y
  have h1 := radialCutoff_le_one y
  by_cases hz : radialCutoff y=0
  · simp [radialDensity,hz]
  have hr : |y|<radialOuter := by
    by_contra h
    exact hz (radialCutoff_zero (le_of_not_gt h))
  have hY : |y|≤Ystar := (hr.trans radial_radii.2.2.2).le
  have hfactor : 0<radialFactor y := by
    have hH := physicalH_between hY
    exact div_pos (physicalH_radial_numerator_pos_all hY) (sq_pos_of_pos (by linarith [hH.1]))
  have hfirst := mul_pos (lt_of_le_of_ne h0 (Ne.symm hz)) hfactor
  unfold radialDensity
  linarith

private theorem radialDensity_compact : HasCompactSupport (fun y => radialDensity y-1) := by
  apply HasCompactSupport.of_support_subset_isCompact
    (isCompact_Icc : IsCompact (Icc (-radialOuter) radialOuter))
  intro y hy
  constructor
  · by_contra h
    have hab : radialOuter≤|y| := by rw [abs_of_neg (by linarith [radial_radii.1,radial_radii.2.2.1] : y<0)]; linarith
    exact hy (by change radialDensity y-1=0; rw [radialDensity_zero_tail hab]; ring)
  · by_contra h
    have hab : radialOuter≤|y| := by rw [abs_of_nonneg (by linarith [radial_radii.1,radial_radii.2.2.1] : 0≤y)]; linarith
    exact hy (by change radialDensity y-1=0; rw [radialDensity_zero_tail hab]; ring)

private def radialDiffeomorph : ℝ ≃ₘ[ℝ] ℝ :=
  RegularArcClock.speedClockDiffeomorph radialDensity radialDensity_smooth radialDensity_pos radialDensity_compact 0
private def radialClock : ℝ→ℝ := RegularArcClock.speedClock radialDensity 0

private theorem radialDiffeomorph_apply (y : ℝ) : radialDiffeomorph y=radialClock y := rfl
private theorem radialClock_smooth : ContDiff ℝ ∞ radialClock :=
  RegularArcClock.speedClock_smooth _ radialDensity_smooth 0
private theorem radialClock_hasDerivAt (y : ℝ) : HasDerivAt radialClock (radialDensity y) y :=
  RegularArcClock.speedClock_hasDerivAt _ radialDensity_smooth.continuous 0 y
private theorem radialClock_strictMono : StrictMono radialClock :=
  strictMono_of_hasDerivAt_pos radialClock_hasDerivAt radialDensity_pos
private theorem radialClock_zero : radialClock 0=0 := by simp [radialClock]

private theorem radialDensity_actual {y : ℝ} (hy : |y|≤radialInner) :
    radialDensity y=radialFactor y := by simp [radialDensity,radialCutoff_one hy]

private theorem radialClock_actual {y : ℝ} (hy : |y|≤radialInner) : radialClock y=rphys y := by
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f:=rphys) (f':=radialDensity) (a:=(0:ℝ)) (b:=y)
    (fun u hu => by
      have hlo : -radialInner≤min (0:ℝ) y := le_min (by linarith [radial_radii.1]) (abs_le.mp hy).1
      have hup : max (0:ℝ) y≤radialInner := max_le radial_radii.1.le (abs_le.mp hy).2
      have huabs : |u|≤radialInner := abs_le.mpr ⟨hlo.trans hu.1,hu.2.trans hup⟩
      have huY : |u|≤Ystar := huabs.trans (radial_radii.2.2.1.trans radial_radii.2.2.2).le
      have h := rphys_hasDerivAt huY
      change HasDerivAt rphys (radialFactor u) u at h
      rwa [radialDensity_actual huabs])
    (radialDensity_smooth.continuous.intervalIntegrable 0 y)
  change (∫ u in (0:ℝ)..y,radialDensity u)=rphys y
  have hzero : rphys 0=0 := by simp [rphys]
  rw [hint,hzero,sub_zero]

private theorem M_closed_y_bounds {s : ℝ} (hs : s∈Icc (-10:ℝ) 10) : |M s 1|≤3/8 := by
  have hlo := (clock_strictMono 1).monotone hs.1
  have hup := (clock_strictMono 1).monotone hs.2
  change fM (-10)≤fM s at hlo
  change fM s≤fM 10 at hup
  rw [fM_closed_endpoints.1] at hlo
  rw [fM_closed_endpoints.2] at hup
  rw [M_padded_coordinates ⟨by linarith [hs.1],by linarith [hs.2]⟩]
  change |2*fM s-35|≤3/8
  apply abs_le.mpr
  constructor <;> linarith

private theorem radialClock_actual_M {s : ℝ} (hs : s∈Icc (-10:ℝ) 10) :
    radialClock (M s 1)=Rt s := by
  rw [radialClock_actual ((M_closed_y_bounds hs).trans radial_radii.2.1.le)]
  exact (Rt_actual_physical ⟨by linarith [hs.1],by linarith [hs.2]⟩).symm

private def modelInner : ℝ := 41/4
private def modelOuter : ℝ := 43/4
private def modelCutoff (s : ℝ) : ℝ := tau ((modelOuter^2-s^2)/(modelOuter^2-modelInner^2))
private def modelFactor (s : ℝ) : ℝ :=
  2*(deriv q s*q (explicitTheta s)-q s*(deriv q (explicitTheta s)*deriv explicitTheta s))/(Um s)^2
private def modelDensity (s : ℝ) : ℝ := modelCutoff s*modelFactor s+(1-modelCutoff s)

private theorem model_radii : 0<modelInner ∧ 10<modelInner ∧ modelInner<modelOuter ∧ modelOuter<11 := by
  norm_num [modelInner,modelOuter]
private theorem modelCutoff_smooth : ContDiff ℝ ∞ modelCutoff := by unfold modelCutoff tau; fun_prop
private theorem modelCutoff_nonneg (s : ℝ) : 0≤modelCutoff s := Real.smoothTransition.nonneg _
private theorem modelCutoff_le_one (s : ℝ) : modelCutoff s≤1 := Real.smoothTransition.le_one _

private theorem modelCutoff_one {s : ℝ} (hs : |s|≤modelInner) : modelCutoff s=1 := by
  have hsq : s^2≤modelInner^2 := by nlinarith [sq_abs s,abs_nonneg s,model_radii.1]
  have hd : 0<modelOuter^2-modelInner^2 := by norm_num [modelInner,modelOuter]
  rw [modelCutoff,tau_one_of_one_le ((one_le_div hd).mpr (by linarith))]

private theorem modelCutoff_zero {s : ℝ} (hs : modelOuter≤|s|) : modelCutoff s=0 := by
  have hsq : modelOuter^2≤s^2 := by nlinarith [sq_abs s,abs_nonneg s,model_radii.1,model_radii.2.2.1]
  have hd : 0≤modelOuter^2-modelInner^2 := by norm_num [modelInner,modelOuter]
  rw [modelCutoff,tau_zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hd)]

private theorem modelFactor_smoothAt {s : ℝ} (hs : s∈Icc (-11:ℝ) 11) : ContDiffAt ℝ ∞ modelFactor s := by
  have hqd : ContDiff ℝ ∞ (deriv q) := (contDiff_infty_iff_deriv.mp q_smooth).2
  have hθd : ContDiff ℝ ∞ (deriv explicitTheta) := (contDiff_infty_iff_deriv.mp explicitTheta_smooth).2
  have hn : ContDiff ℝ ∞ (fun x : ℝ => 2*(deriv q x*q (explicitTheta x)-
      q x*(deriv q (explicitTheta x)*deriv explicitTheta x))) :=
    contDiff_const.mul ((hqd.mul (q_smooth.comp explicitTheta_smooth)).sub
      (q_smooth.mul ((hqd.comp explicitTheta_smooth).mul hθd)))
  exact hn.contDiffAt.div (Um_smooth.pow 2).contDiffAt (pow_ne_zero _ (Um_pos hs).ne')

private theorem modelDensity_tail {s : ℝ} (hs : modelOuter≤|s|) : modelDensity s=1 := by
  simp [modelDensity,modelCutoff_zero hs]

private theorem modelDensity_smooth : ContDiff ℝ ∞ modelDensity := by
  apply contDiff_iff_contDiffAt.mpr
  intro s
  by_cases hs : |s|<11
  · exact (modelCutoff_smooth.contDiffAt.mul (modelFactor_smoothAt (abs_le.mp hs.le))).add
      (contDiffAt_const.sub modelCutoff_smooth.contDiffAt)
  · have hbound : modelOuter < |s| := model_radii.2.2.2.trans_le (le_of_not_gt hs)
    have ho : IsOpen {x : ℝ | modelOuter < |x|} := isOpen_lt continuous_const continuous_abs
    have hev : ∀ᶠ x in 𝓝 s,modelOuter < |x| := ho.mem_nhds hbound
    apply (contDiffAt_const : ContDiffAt ℝ ∞ (fun _ : ℝ => (1:ℝ)) s).congr_of_eventuallyEq
    filter_upwards [hev] with x hx
    exact modelDensity_tail hx.le

private theorem modelDensity_pos (s : ℝ) : 0<modelDensity s := by
  have h0 := modelCutoff_nonneg s
  have h1 := modelCutoff_le_one s
  by_cases hz : modelCutoff s=0
  · simp [modelDensity,hz]
  have hr : |s|<modelOuter := by
    by_contra h
    exact hz (modelCutoff_zero (le_of_not_gt h))
  have hs : s∈Icc (-11:ℝ) 11 := abs_le.mp (hr.trans model_radii.2.2.2).le
  have hfactor : 0<modelFactor s :=
    div_pos (mul_pos (by norm_num) (Rm_numerator_pos hs)) (sq_pos_of_pos (Um_pos hs))
  have hfirst := mul_pos (lt_of_le_of_ne h0 (Ne.symm hz)) hfactor
  unfold modelDensity
  linarith

private theorem modelDensity_compact : HasCompactSupport (fun s => modelDensity s-1) := by
  apply HasCompactSupport.of_support_subset_isCompact
    (isCompact_Icc : IsCompact (Icc (-modelOuter) modelOuter))
  intro s hs
  constructor
  · by_contra h
    have hab : modelOuter≤|s| := by rw [abs_of_neg (by linarith [model_radii.1,model_radii.2.2.1] : s<0)]; linarith
    exact hs (by change modelDensity s-1=0; rw [modelDensity_tail hab]; ring)
  · by_contra h
    have hab : modelOuter≤|s| := by rw [abs_of_nonneg (by linarith [model_radii.1,model_radii.2.2.1] : 0≤s)]; linarith
    exact hs (by change modelDensity s-1=0; rw [modelDensity_tail hab]; ring)

private def modelBaseDiffeomorph : ℝ ≃ₘ[ℝ] ℝ :=
  RegularArcClock.speedClockDiffeomorph modelDensity modelDensity_smooth modelDensity_pos modelDensity_compact 0
private def modelDiffeomorph : ℝ ≃ₘ[ℝ] ℝ := modelBaseDiffeomorph.trans
  (TwoBoxConnectorSourceCharts.affineDiffeomorph (-1) 1 (by norm_num))
private def modelClock (s : ℝ) : ℝ := -1+RegularArcClock.speedClock modelDensity 0 s
private def modelInverse : ℝ→ℝ := modelDiffeomorph.symm

private theorem modelDiffeomorph_apply (s : ℝ) : modelDiffeomorph s=modelClock s := by
  change -1+1*RegularArcClock.speedClock modelDensity 0 s= -1+RegularArcClock.speedClock modelDensity 0 s
  rw [one_mul]
private theorem modelClock_smooth : ContDiff ℝ ∞ modelClock :=
  contDiff_const.add (RegularArcClock.speedClock_smooth _ modelDensity_smooth 0)
private theorem modelClock_hasDerivAt (s : ℝ) : HasDerivAt modelClock (modelDensity s) s :=
  (RegularArcClock.speedClock_hasDerivAt _ modelDensity_smooth.continuous 0 s).const_add (-1)
private theorem modelClock_strictMono : StrictMono modelClock :=
  strictMono_of_hasDerivAt_pos modelClock_hasDerivAt modelDensity_pos
private theorem modelInverse_smooth : ContDiff ℝ ∞ modelInverse := modelDiffeomorph.symm.contMDiff.contDiff
private theorem modelInverse_modelClock (s : ℝ) : modelInverse (modelClock s)=s := by
  simpa only [modelInverse,modelDiffeomorph_apply] using modelDiffeomorph.symm_apply_apply s
private theorem modelClock_modelInverse (r : ℝ) : modelClock (modelInverse r)=r := by
  simpa only [modelInverse,modelDiffeomorph_apply] using modelDiffeomorph.apply_symm_apply r

private theorem modelClock_actual {s : ℝ} (hs : |s|≤modelInner) : modelClock s=Rm s := by
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f:=Rm) (f':=modelDensity) (a:=(0:ℝ)) (b:=s)
    (fun u hu => by
      have hlo : -modelInner≤min (0:ℝ) s := le_min (by linarith [model_radii.1]) (abs_le.mp hs).1
      have hup : max (0:ℝ) s≤modelInner := max_le model_radii.1.le (abs_le.mp hs).2
      have huabs : |u|≤modelInner := abs_le.mpr ⟨hlo.trans hu.1,hu.2.trans hup⟩
      have huIcc : u∈Icc (-11:ℝ) 11 := abs_le.mp (huabs.trans (model_radii.2.2.1.trans model_radii.2.2.2).le)
      have h := Rm_hasDerivAt huIcc
      change HasDerivAt Rm (modelFactor u) u at h
      simpa only [modelDensity,modelCutoff_one huabs,one_mul,sub_self,add_zero] using h)
    (modelDensity_smooth.continuous.intervalIntegrable 0 s)
  change -1+(∫ u in (0:ℝ)..s,modelDensity u)=Rm s
  rw [hint,Rm_zero]
  ring

private theorem modelClock_zero : modelClock 0= -1 := by
  exact (modelClock_actual (by norm_num [modelInner] : |(0:ℝ)|≤modelInner)).trans Rm_zero
private theorem modelClock_quarter : modelClock (1/4:ℝ)=1 := by
  exact (modelClock_actual (by norm_num [modelInner] : |(1/4:ℝ)|≤modelInner)).trans Rm_quarter
private theorem modelInverse_neg_one : modelInverse (-1)=0 := by
  simpa only [modelClock_zero] using modelInverse_modelClock 0
private theorem modelInverse_one : modelInverse 1=1/4 := by
  simpa only [modelClock_quarter] using modelInverse_modelClock (1/4:ℝ)

private def radialInverse : ℝ→ℝ := radialDiffeomorph.symm
private theorem radialInverse_smooth : ContDiff ℝ ∞ radialInverse := radialDiffeomorph.symm.contMDiff.contDiff
private theorem radialInverse_radialClock (y : ℝ) : radialInverse (radialClock y)=y := radialDiffeomorph.symm_apply_apply y
private theorem radialClock_radialInverse (r : ℝ) : radialClock (radialInverse r)=r := radialDiffeomorph.apply_symm_apply r

private theorem physicalH_quarter : physicalH (1/4:ℝ)=1/4 := by
  have hH := physicalH_between (by norm_num [Ystar] : |(1/4:ℝ)|≤Ystar)
  have hx := physicalH_inverse_spec (by norm_num [Ystar] : |(1/4:ℝ)|≤Ystar)
  have he : mu (1/4:ℝ)=xiT (1/4:ℝ) := by
    rw [mu_eq_pos (by norm_num)]
    unfold muPos xiT
    rw [xMpos_quarter,xTpos_quarter]
  apply xiT_strictAntiOn.injOn (show 0≤physicalH (1/4:ℝ) by linarith [hH.1]) (by norm_num)
  exact hx.trans he

private theorem radialClock_quarter : radialClock (1/4:ℝ)=1 := by
  rw [radialClock_actual (by norm_num [radialInner] : |(1/4:ℝ)|≤radialInner),rphys,physicalH_quarter]
  norm_num

private theorem radialFactor_reflect (y : ℝ) : radialFactor (-y)=radialFactor y := by
  unfold radialFactor
  rw [physicalH_reflect,physicalH_deriv_reflect]
  ring
private theorem radialCutoff_reflect (y : ℝ) : radialCutoff (-y)=radialCutoff y := by simp [radialCutoff]
private theorem radialDensity_reflect (y : ℝ) : radialDensity (-y)=radialDensity y := by
  unfold radialDensity
  rw [radialCutoff_reflect,radialFactor_reflect]
private theorem radialClock_reflect (y : ℝ) : radialClock (-y)= -radialClock y := by
  have he : (∫ u in (0:ℝ)..y,radialDensity u)=(∫ u in (0:ℝ)..y,radialDensity (-u)) :=
    intervalIntegral.integral_congr (fun u _ => (radialDensity_reflect u).symm)
  rw [intervalIntegral.integral_comp_neg,neg_zero] at he
  rw [intervalIntegral.integral_symm (f:=radialDensity) (a:=(0:ℝ)) (b:=(-y))] at he
  unfold radialClock RegularArcClock.speedClock
  linarith

private def targetSourceDiffeomorph : ℝ ≃ₘ[ℝ] ℝ := (clockDiffeomorph 1).trans
  (TwoBoxConnectorSourceCharts.affineDiffeomorph (-35) 2 (by norm_num))
private def targetSourceClock (s : ℝ) : ℝ := 2*fM s-35
private def targetRadialDiffeomorph : ℝ ≃ₘ[ℝ] ℝ := targetSourceDiffeomorph.trans radialDiffeomorph
private def targetRadialClock (s : ℝ) : ℝ := radialClock (targetSourceClock s)

private theorem targetSourceDiffeomorph_apply (s : ℝ) : targetSourceDiffeomorph s=targetSourceClock s := by
  change -35+2*(clockDiffeomorph 1 s)=2*fM s-35
  rw [clockDiffeomorph_apply]
  change -35+2*fM s=2*fM s-35
  ring
private theorem targetRadialDiffeomorph_apply (s : ℝ) : targetRadialDiffeomorph s=targetRadialClock s := by
  change radialDiffeomorph (targetSourceDiffeomorph s)=radialClock (targetSourceClock s)
  rw [targetSourceDiffeomorph_apply,radialDiffeomorph_apply]
private theorem targetSourceClock_smooth : ContDiff ℝ ∞ targetSourceClock :=
  (contDiff_const.mul (clock_smooth 1)).sub contDiff_const
private theorem targetRadialClock_smooth : ContDiff ℝ ∞ targetRadialClock :=
  radialClock_smooth.comp targetSourceClock_smooth
private theorem targetSourceClock_hasDerivAt (s : ℝ) : HasDerivAt targetSourceClock (2*density 1 s) s :=
  ((clock_hasDerivAt 1 s).const_mul 2).sub_const 35
private theorem targetRadialClock_hasDerivAt (s : ℝ) : HasDerivAt targetRadialClock
    (radialDensity (targetSourceClock s)*(2*density 1 s)) s :=
  (radialClock_hasDerivAt (targetSourceClock s)).comp (h:=targetSourceClock) s (targetSourceClock_hasDerivAt s)
private theorem targetRadialClock_deriv_pos (s : ℝ) : 0<deriv targetRadialClock s := by
  rw [(targetRadialClock_hasDerivAt s).deriv]
  exact mul_pos (radialDensity_pos _) (mul_pos (by norm_num) (density_pos 1 s))
private theorem targetRadialClock_actual {s : ℝ} (hs : s∈Icc (-10:ℝ) 10) : targetRadialClock s=Rt s := by
  have hy : M s 1=targetSourceClock s := by
    rw [M_padded_coordinates ⟨by linarith [hs.1],by linarith [hs.2]⟩]
    rfl
  unfold targetRadialClock
  rw [←hy]
  exact radialClock_actual_M hs
private theorem targetSourceClock_zero : targetSourceClock 0= -(1/4) := by
  norm_num [targetSourceClock,fM,clock,RegularArcClock.speedClock,clockOffset]
private theorem targetSourceClock_quarter : targetSourceClock (1/4:ℝ)=1/4 := by
  unfold targetSourceClock
  rw [fM_quarter]
  norm_num
private theorem targetRadialClock_zero : targetRadialClock 0= -1 := by
  rw [targetRadialClock,targetSourceClock_zero,radialClock_reflect,radialClock_quarter]
private theorem targetRadialClock_quarter : targetRadialClock (1/4:ℝ)=1 := by
  rw [targetRadialClock,targetSourceClock_quarter,radialClock_quarter]

private def localAngularDiffeomorph : ℝ ≃ₘ[ℝ] ℝ := modelDiffeomorph.symm.trans targetRadialDiffeomorph
private def localAngular (r : ℝ) : ℝ := targetRadialClock (modelInverse r)
private theorem localAngularDiffeomorph_apply (r : ℝ) : localAngularDiffeomorph r=localAngular r := by
  change targetRadialDiffeomorph (modelInverse r)=localAngular r
  rw [targetRadialDiffeomorph_apply]
  rfl
private theorem localAngular_smooth : ContDiff ℝ ∞ localAngular := targetRadialClock_smooth.comp modelInverse_smooth
private theorem modelInverse_formula (r : ℝ) : modelInverse r=modelBaseDiffeomorph.symm (r+1) := by
  change modelBaseDiffeomorph.symm ((r-(-1))/1)=modelBaseDiffeomorph.symm (r+1)
  rw [div_one,sub_neg_eq_add]
private theorem modelInverse_hasDerivAt (r : ℝ) : HasDerivAt modelInverse ((modelDensity (modelInverse r))⁻¹) r := by
  have hr := RegularArcClock.speedClockDiffeomorph_symm_hasDerivAt modelDensity modelDensity_smooth
    modelDensity_pos modelDensity_compact 0 (r+1)
  change HasDerivAt modelBaseDiffeomorph.symm ((modelDensity (modelBaseDiffeomorph.symm (r+1)))⁻¹) (r+1) at hr
  have hc : HasDerivAt (fun v : ℝ => modelBaseDiffeomorph.symm (v+1))
      ((modelDensity (modelBaseDiffeomorph.symm (r+1)))⁻¹) r := by
    simpa only [Function.comp_def,id_eq,mul_one] using
      hr.comp (h:=fun v : ℝ => v+1) r ((hasDerivAt_id r).add_const 1)
  rw [←modelInverse_formula r] at hc
  have heq : (fun v : ℝ => modelBaseDiffeomorph.symm (v+1))=modelInverse :=
    funext (fun v => (modelInverse_formula v).symm)
  rwa [heq] at hc
private theorem localAngular_hasDerivAt (r : ℝ) : HasDerivAt localAngular
    (deriv targetRadialClock (modelInverse r)*(modelDensity (modelInverse r))⁻¹) r :=
  ((targetRadialClock_smooth.differentiable (by simp) (modelInverse r)).hasDerivAt).comp
    (h:=modelInverse) r (modelInverse_hasDerivAt r)
private theorem localAngular_deriv_pos (r : ℝ) : 0<deriv localAngular r := by
  rw [(localAngular_hasDerivAt r).deriv]
  exact mul_pos (targetRadialClock_deriv_pos _) (inv_pos.mpr (modelDensity_pos _))
private theorem localAngular_modelClock (s : ℝ) : localAngular (modelClock s)=targetRadialClock s := by
  rw [localAngular,modelInverse_modelClock]
private theorem localAngular_actual {s : ℝ} (hs : s∈Icc (-10:ℝ) 10) : localAngular (Rm s)=Rt s := by
  have hmodel := modelClock_actual (s:=s) ((abs_le.mpr hs).trans model_radii.2.1.le)
  rw [←hmodel,localAngular_modelClock,targetRadialClock_actual hs]
private theorem localAngular_neg_one : localAngular (-1)= -1 := by
  rw [localAngular,modelInverse_neg_one,targetRadialClock_zero]
private theorem localAngular_one : localAngular 1=1 := by
  rw [localAngular,modelInverse_one,targetRadialClock_quarter]

private def angularLeftInner : ℝ := min (modelClock (-10)) (-5)-1
private def angularRightInner : ℝ := max (modelClock 10) 5+1
private def angularLeftOuter : ℝ := angularLeftInner-1
private def angularRightOuter : ℝ := angularRightInner+1
private def angularCutoff (r : ℝ) : ℝ := tau (r-angularLeftOuter)*tau (angularRightOuter-r)
private def angularBaseDensity (r : ℝ) : ℝ :=
  angularCutoff r*deriv localAngular r+(1-angularCutoff r)
private def angularBaseClock (r : ℝ) : ℝ := localAngular 0+RegularArcClock.speedClock angularBaseDensity 0 r

private theorem angular_window : angularLeftOuter<angularLeftInner ∧ angularLeftInner≤ -6 ∧
    (6:ℝ)≤angularRightInner ∧ angularRightInner<angularRightOuter := by
  have hl := min_le_right (modelClock (-10)) (-5)
  have hr := le_max_right (modelClock 10) (5:ℝ)
  unfold angularLeftOuter angularLeftInner angularRightOuter angularRightInner
  exact ⟨by linarith,by linarith,by linarith,by linarith⟩
private theorem angularCutoff_smooth : ContDiff ℝ ∞ angularCutoff := by unfold angularCutoff tau; fun_prop
private theorem angularCutoff_nonneg (r : ℝ) : 0≤angularCutoff r :=
  mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)
private theorem angularCutoff_le_one (r : ℝ) : angularCutoff r≤1 := by
  have h0 := Real.smoothTransition.nonneg (angularRightOuter-r)
  have h1 := Real.smoothTransition.le_one (r-angularLeftOuter)
  have h2 := Real.smoothTransition.le_one (angularRightOuter-r)
  unfold angularCutoff
  nlinarith
private theorem angularCutoff_one {r : ℝ} (hr : r∈Icc angularLeftInner angularRightInner) : angularCutoff r=1 := by
  rw [angularCutoff,tau_one_of_one_le (by unfold angularLeftOuter; linarith [hr.1]),
    tau_one_of_one_le (by unfold angularRightOuter; linarith [hr.2])]
  norm_num
private theorem angularCutoff_zero_left {r : ℝ} (hr : r≤angularLeftOuter) : angularCutoff r=0 := by
  rw [angularCutoff,tau_zero_of_nonpos (by linarith : r-angularLeftOuter≤0),zero_mul]
private theorem angularCutoff_zero_right {r : ℝ} (hr : angularRightOuter≤r) : angularCutoff r=0 := by
  rw [angularCutoff,tau_zero_of_nonpos (by linarith : angularRightOuter-r≤0),mul_zero]
private theorem angularBaseDensity_smooth : ContDiff ℝ ∞ angularBaseDensity := by
  have hd : ContDiff ℝ ∞ (deriv localAngular) := (contDiff_infty_iff_deriv.mp localAngular_smooth).2
  exact (angularCutoff_smooth.mul hd).add (contDiff_const.sub angularCutoff_smooth)
private theorem angularBaseDensity_pos (r : ℝ) : 0<angularBaseDensity r := by
  have h0 := angularCutoff_nonneg r
  have h1 := angularCutoff_le_one r
  have hd := localAngular_deriv_pos r
  by_cases hz : angularCutoff r=0
  · simp [angularBaseDensity,hz]
  have hfirst := mul_pos (lt_of_le_of_ne h0 (Ne.symm hz)) hd
  unfold angularBaseDensity
  linarith
private theorem angularBaseDensity_one_left {r : ℝ} (hr : r≤angularLeftOuter) : angularBaseDensity r=1 := by
  simp [angularBaseDensity,angularCutoff_zero_left hr]
private theorem angularBaseDensity_one_right {r : ℝ} (hr : angularRightOuter≤r) : angularBaseDensity r=1 := by
  simp [angularBaseDensity,angularCutoff_zero_right hr]
private theorem angularBaseDensity_compact : HasCompactSupport (fun r => angularBaseDensity r-1) := by
  apply HasCompactSupport.of_support_subset_isCompact
    (isCompact_Icc : IsCompact (Icc angularLeftOuter angularRightOuter))
  intro r hr
  constructor
  · by_contra h
    exact hr (by change angularBaseDensity r-1=0; rw [angularBaseDensity_one_left (le_of_not_ge h)]; ring)
  · by_contra h
    exact hr (by change angularBaseDensity r-1=0; rw [angularBaseDensity_one_right (le_of_not_ge h)]; ring)
private theorem angularBaseClock_smooth : ContDiff ℝ ∞ angularBaseClock :=
  contDiff_const.add (RegularArcClock.speedClock_smooth _ angularBaseDensity_smooth 0)
private theorem angularBaseClock_hasDerivAt (r : ℝ) : HasDerivAt angularBaseClock (angularBaseDensity r) r := by
  exact (RegularArcClock.speedClock_hasDerivAt _ angularBaseDensity_smooth.continuous 0 r).const_add (localAngular 0)
private theorem angularBaseClock_actual {r : ℝ} (hr : r∈Icc angularLeftInner angularRightInner) :
    angularBaseClock r=localAngular r := by
  have heq : (∫ u in (0:ℝ)..r,angularBaseDensity u)=(∫ u in (0:ℝ)..r,deriv localAngular u) := by
    apply intervalIntegral.integral_congr
    intro u hu
    have hlo : angularLeftInner≤min (0:ℝ) r := le_min (by linarith [angular_window.2.1]) hr.1
    have hup : max (0:ℝ) r≤angularRightInner := max_le (by linarith [angular_window.2.2.1]) hr.2
    have hui : u∈Icc angularLeftInner angularRightInner := ⟨hlo.trans hu.1,hu.2.trans hup⟩
    simp [angularBaseDensity,angularCutoff_one hui]
  have hd : ContDiff ℝ ∞ (deriv localAngular) := (contDiff_infty_iff_deriv.mp localAngular_smooth).2
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u _ => (localAngular_smooth.differentiable (by simp) u).hasDerivAt)
    (hd.continuous.intervalIntegrable 0 r)
  unfold angularBaseClock RegularArcClock.speedClock
  rw [heq,hint]
  ring
private theorem angular_window_actual {s : ℝ} (hs : s∈Icc (-10:ℝ) 10) :
    Rm s∈Icc angularLeftInner angularRightInner := by
  have hlo := modelClock_strictMono.monotone hs.1
  have hup := modelClock_strictMono.monotone hs.2
  rw [modelClock_actual ((abs_le.mpr hs).trans model_radii.2.1.le)] at hlo hup
  unfold angularLeftInner angularRightInner
  constructor
  · have h := min_le_left (modelClock (-10)) (-5)
    linarith
  · have h := le_max_left (modelClock 10) (5:ℝ)
    linarith
private theorem angularBaseClock_model_actual {s : ℝ} (hs : s∈Icc (-10:ℝ) 10) :
    angularBaseClock (Rm s)=Rt s :=
  (angularBaseClock_actual (angular_window_actual hs)).trans (localAngular_actual hs)

/- Both tail offsets must be cancelled by genuine signed masses on disjoint
   remote intervals. These definitions are actual and introduce no certificate. -/
private def angularMinusOffset : ℝ := angularBaseClock angularLeftOuter-angularLeftOuter
private def angularPlusOffset : ℝ := angularBaseClock angularRightOuter-angularRightOuter
private def angularLeftPulseStart : ℝ := angularLeftOuter-tailWidth angularMinusOffset-2
private def angularRightPulseStart : ℝ := angularRightOuter+2
private def angularDensity (r : ℝ) : ℝ := angularBaseDensity r+
  tailCorrection angularMinusOffset angularLeftPulseStart r+
  tailCorrection (-angularPlusOffset) angularRightPulseStart r

private theorem tailCorrection_zero_left (M L : ℝ) {r : ℝ} (hr : r≤L) : tailCorrection M L r=0 := by
  rw [tailCorrection,tailBump_zero_left M L hr,mul_zero]
private theorem tailCorrection_zero_right (M L : ℝ) {r : ℝ} (hr : L+tailWidth M≤r) : tailCorrection M L r=0 := by
  rw [tailCorrection,tailBump_zero_right M L hr,mul_zero]
private theorem tailCorrection_integral_before (M L a b : ℝ) (ha : a≤L) (hb : b≤L) :
    (∫ r in a..b,tailCorrection M L r)=0 := by
  rw [intervalIntegral.integral_congr (g:=fun _ => (0:ℝ))]
  · simp
  · intro r hr
    exact tailCorrection_zero_left M L (hr.2.trans (max_le ha hb))
private theorem tailCorrection_integral_after (M L a b : ℝ)
    (ha : L+tailWidth M≤a) (hb : L+tailWidth M≤b) :
    (∫ r in a..b,tailCorrection M L r)=0 := by
  rw [intervalIntegral.integral_congr (g:=fun _ => (0:ℝ))]
  · simp
  · intro r hr
    exact tailCorrection_zero_right M L ((le_min ha hb).trans hr.1)
private theorem tailCorrection_integral_full (M L : ℝ) {a b : ℝ}
    (ha : a≤L) (hb : L+tailWidth M≤b) : (∫ r in a..b,tailCorrection M L r)=M := by
  have hc := (tailCorrection_smooth M L).continuous
  have h1 := intervalIntegral.integral_add_adjacent_intervals (μ:=volume)
    (hc.intervalIntegrable a L) (hc.intervalIntegrable L (L+tailWidth M))
  have h2 := intervalIntegral.integral_add_adjacent_intervals (μ:=volume)
    (hc.intervalIntegrable a (L+tailWidth M)) (hc.intervalIntegrable (L+tailWidth M) b)
  rw [tailCorrection_integral_before M L a L ha le_rfl,tailCorrection_integral] at h1
  rw [tailCorrection_integral_after M L (L+tailWidth M) b le_rfl hb] at h2
  linarith

private theorem angular_slot_geometry :
    angularLeftPulseStart+tailWidth angularMinusOffset=angularLeftOuter-2 ∧
    angularLeftOuter<angularRightOuter ∧ angularRightPulseStart=angularRightOuter+2 := by
  unfold angularLeftPulseStart angularRightPulseStart
  exact ⟨by ring,by linarith [angular_window.1,angular_window.2.1,angular_window.2.2.1,angular_window.2.2.2],rfl⟩
private theorem angularDensity_smooth : ContDiff ℝ ∞ angularDensity :=
  (angularBaseDensity_smooth.add (tailCorrection_smooth _ _)).add (tailCorrection_smooth _ _)
private theorem angularDensity_pos (r : ℝ) : 0<angularDensity r := by
  by_cases hL : r≤angularLeftOuter
  · have hright : tailCorrection (-angularPlusOffset) angularRightPulseStart r=0 :=
      tailCorrection_zero_left _ _ (by rw [angular_slot_geometry.2.2]; linarith [angular_slot_geometry.2.1])
    rw [angularDensity,angularBaseDensity_one_left hL,hright,add_zero]
    have h := tailCorrection_density_bound angularMinusOffset angularLeftPulseStart r
    linarith
  by_cases hR : angularRightOuter≤r
  · have hleft : tailCorrection angularMinusOffset angularLeftPulseStart r=0 :=
      tailCorrection_zero_right _ _ (by rw [angular_slot_geometry.1]; linarith [angular_slot_geometry.2.1])
    rw [angularDensity,angularBaseDensity_one_right hR,hleft,add_zero]
    have h := tailCorrection_density_bound (-angularPlusOffset) angularRightPulseStart r
    linarith
  have hleft : tailCorrection angularMinusOffset angularLeftPulseStart r=0 :=
    tailCorrection_zero_right _ _ (by rw [angular_slot_geometry.1]; linarith)
  have hright : tailCorrection (-angularPlusOffset) angularRightPulseStart r=0 :=
    tailCorrection_zero_left _ _ (by rw [angular_slot_geometry.2.2]; linarith)
  rw [angularDensity,hleft,hright,add_zero,add_zero]
  exact angularBaseDensity_pos r
private theorem angularDensity_compact : HasCompactSupport (fun r => angularDensity r-1) := by
  have heq : (fun r : ℝ => angularDensity r-1)=(fun r : ℝ =>
      (angularBaseDensity r-1)+tailCorrection angularMinusOffset angularLeftPulseStart r+
        tailCorrection (-angularPlusOffset) angularRightPulseStart r) := by
    funext r
    unfold angularDensity
    ring
  rw [heq]
  exact (angularBaseDensity_compact.add (tailCorrection_compact _ _)).add (tailCorrection_compact _ _)
private def angularDiffeomorph : ℝ ≃ₘ[ℝ] ℝ :=
  (RegularArcClock.speedClockDiffeomorph angularDensity angularDensity_smooth angularDensity_pos angularDensity_compact 0).trans
    (TwoBoxConnectorSourceCharts.affineDiffeomorph (localAngular 0) 1 (by norm_num))

private def angularClock (r : ℝ) : ℝ := localAngular 0+RegularArcClock.speedClock angularDensity 0 r
private theorem angularDiffeomorph_apply (r : ℝ) : angularDiffeomorph r=angularClock r := by
  change localAngular 0+1*RegularArcClock.speedClock angularDensity 0 r=angularClock r
  rw [one_mul]
  rfl
private theorem angularClock_smooth : ContDiff ℝ ∞ angularClock :=
  contDiff_const.add (RegularArcClock.speedClock_smooth _ angularDensity_smooth 0)
private theorem angularClock_hasDerivAt (r : ℝ) : HasDerivAt angularClock (angularDensity r) r :=
  (RegularArcClock.speedClock_hasDerivAt _ angularDensity_smooth.continuous 0 r).const_add (localAngular 0)
private theorem angularClock_strictMono : StrictMono angularClock :=
  strictMono_of_hasDerivAt_pos angularClock_hasDerivAt angularDensity_pos
private def angularInverse : ℝ→ℝ := angularDiffeomorph.symm
private theorem angularInverse_smooth : ContDiff ℝ ∞ angularInverse := angularDiffeomorph.symm.contMDiff.contDiff
private theorem angularInverse_angularClock (r : ℝ) : angularInverse (angularClock r)=r := by
  simpa only [angularInverse,angularDiffeomorph_apply] using angularDiffeomorph.symm_apply_apply r
private theorem angularClock_angularInverse (r : ℝ) : angularClock (angularInverse r)=r := by
  simpa only [angularInverse,angularDiffeomorph_apply] using angularDiffeomorph.apply_symm_apply r

private theorem angularBaseClock_left {r : ℝ} (hr : r≤angularLeftOuter) :
    angularBaseClock r=r+angularMinusOffset := by
  have hi : (∫ u in angularLeftOuter..r,angularBaseDensity u)=r-angularLeftOuter := by
    rw [intervalIntegral.integral_congr (g:=fun _ => (1:ℝ))]
    · simp
    · intro u hu
      exact angularBaseDensity_one_left (hu.2.trans (max_le le_rfl hr))
  have hc := angularBaseDensity_smooth.continuous
  have h := intervalIntegral.integral_add_adjacent_intervals (μ:=volume)
    (hc.intervalIntegrable (0:ℝ) angularLeftOuter) (hc.intervalIntegrable angularLeftOuter r)
  rw [hi] at h
  unfold angularMinusOffset angularBaseClock RegularArcClock.speedClock
  linarith
private theorem angularBaseClock_right {r : ℝ} (hr : angularRightOuter≤r) :
    angularBaseClock r=r+angularPlusOffset := by
  have hi : (∫ u in angularRightOuter..r,angularBaseDensity u)=r-angularRightOuter := by
    rw [intervalIntegral.integral_congr (g:=fun _ => (1:ℝ))]
    · simp
    · intro u hu
      exact angularBaseDensity_one_right ((le_min le_rfl hr).trans hu.1)
  have hc := angularBaseDensity_smooth.continuous
  have h := intervalIntegral.integral_add_adjacent_intervals (μ:=volume)
    (hc.intervalIntegrable (0:ℝ) angularRightOuter) (hc.intervalIntegrable angularRightOuter r)
  rw [hi] at h
  unfold angularPlusOffset angularBaseClock RegularArcClock.speedClock
  linarith
private theorem angularClock_integrals (r : ℝ) : angularClock r=angularBaseClock r+
    (∫ u in (0:ℝ)..r,tailCorrection angularMinusOffset angularLeftPulseStart u)+
    (∫ u in (0:ℝ)..r,tailCorrection (-angularPlusOffset) angularRightPulseStart u) := by
  have hB := angularBaseDensity_smooth.continuous.intervalIntegrable (μ:=volume) (0:ℝ) r
  have hL := (tailCorrection_smooth angularMinusOffset angularLeftPulseStart).continuous.intervalIntegrable (μ:=volume) (0:ℝ) r
  have hR := (tailCorrection_smooth (-angularPlusOffset) angularRightPulseStart).continuous.intervalIntegrable (μ:=volume) (0:ℝ) r
  unfold angularClock angularBaseClock RegularArcClock.speedClock angularDensity
  rw [intervalIntegral.integral_add (hB.add hL) hR,intervalIntegral.integral_add hB hL]
  ring
private theorem angular_left_pulse_after {r : ℝ} (hr : angularLeftOuter≤r) :
    (∫ u in (0:ℝ)..r,tailCorrection angularMinusOffset angularLeftPulseStart u)=0 := by
  apply tailCorrection_integral_after
  · rw [angular_slot_geometry.1]
    linarith [angular_window.1,angular_window.2.1]
  · rw [angular_slot_geometry.1]
    linarith
private theorem angular_right_pulse_before {r : ℝ} (hr : r≤angularRightOuter) :
    (∫ u in (0:ℝ)..r,tailCorrection (-angularPlusOffset) angularRightPulseStart u)=0 := by
  apply tailCorrection_integral_before
  · rw [angular_slot_geometry.2.2]
    linarith [angular_window.2.2.1,angular_window.2.2.2]
  · rw [angular_slot_geometry.2.2]
    linarith
private theorem angularClock_actual {r : ℝ} (hr : r∈Icc angularLeftInner angularRightInner) :
    angularClock r=localAngular r := by
  rw [angularClock_integrals,
    angular_left_pulse_after (angular_window.1.le.trans hr.1),
    angular_right_pulse_before (hr.2.trans angular_window.2.2.2.le),add_zero,add_zero]
  exact angularBaseClock_actual hr
private theorem angularClock_model_actual {s : ℝ} (hs : s∈Icc (-10:ℝ) 10) :
    angularClock (Rm s)=Rt s :=
  (angularClock_actual (angular_window_actual hs)).trans (localAngular_actual hs)
private theorem angularClock_neg_one : angularClock (-1)= -1 := by
  rw [angularClock_actual ⟨by linarith [angular_window.2.1],by linarith [angular_window.2.2.1]⟩]
  exact localAngular_neg_one
private theorem angularClock_one : angularClock 1=1 := by
  rw [angularClock_actual ⟨by linarith [angular_window.2.1],by linarith [angular_window.2.2.1]⟩]
  exact localAngular_one
private theorem angularClock_left_identity {r : ℝ} (hr : r≤angularLeftPulseStart) : angularClock r=r := by
  have he : angularLeftPulseStart+tailWidth angularMinusOffset≤(0:ℝ) := by
    rw [angular_slot_geometry.1]
    linarith [angular_window.1,angular_window.2.1]
  have hL : (∫ u in (0:ℝ)..r,tailCorrection angularMinusOffset angularLeftPulseStart u)= -angularMinusOffset := by
    rw [intervalIntegral.integral_symm]
    rw [tailCorrection_integral_full angularMinusOffset angularLeftPulseStart hr he]
  have hro : r≤angularLeftOuter := by
    unfold angularLeftPulseStart at hr
    linarith [tailWidth_pos angularMinusOffset]
  rw [angularClock_integrals,angularBaseClock_left hro,hL,
    angular_right_pulse_before (hro.trans angular_slot_geometry.2.1.le)]
  ring
private theorem angularClock_right_identity {r : ℝ}
    (hr : angularRightPulseStart+tailWidth (-angularPlusOffset)≤r) : angularClock r=r := by
  have hs : (0:ℝ)≤angularRightPulseStart := by
    rw [angular_slot_geometry.2.2]
    linarith [angular_window.2.2.1,angular_window.2.2.2]
  have hR : (∫ u in (0:ℝ)..r,tailCorrection (-angularPlusOffset) angularRightPulseStart u)= -angularPlusOffset :=
    tailCorrection_integral_full _ _ hs hr
  have hro : angularRightOuter≤r := by
    rw [angular_slot_geometry.2.2] at hr
    linarith [tailWidth_pos (-angularPlusOffset)]
  rw [angularClock_integrals,angularBaseClock_right hro,
    angular_left_pulse_after (angular_slot_geometry.2.1.le.trans hro),hR]
  ring

private def angularTime (t r : ℝ) : ℝ := (1-tau t)*r+tau t*angularClock r
private theorem angularTime_smooth : ContDiff ℝ ∞ (fun tx : ℝ × ℝ => angularTime tx.1 tx.2) := by
  exact ((contDiff_const.sub (Real.smoothTransition.contDiff.comp contDiff_fst)).mul contDiff_snd).add
    ((Real.smoothTransition.contDiff.comp contDiff_fst).mul (angularClock_smooth.comp contDiff_snd))
private theorem angularTime_hasDerivAt (t r : ℝ) : HasDerivAt (angularTime t)
    ((1-tau t)+tau t*angularDensity r) r := by
  change HasDerivAt (fun s : ℝ => (1-tau t)*s+tau t*angularClock s)
    ((1-tau t)+tau t*angularDensity r) r
  simpa only [id_eq,mul_one] using ((hasDerivAt_id r).const_mul (1-tau t)).fun_add
    ((angularClock_hasDerivAt r).const_mul (tau t))
private theorem angularTime_slope_pos (t r : ℝ) : 0<(1-tau t)+tau t*angularDensity r := by
  have h0 := Real.smoothTransition.nonneg t
  have h1 := Real.smoothTransition.le_one t
  have hd := angularDensity_pos r
  by_cases hz : tau t=0
  · rw [hz]
    norm_num
  have hprod := mul_pos (lt_of_le_of_ne h0 (Ne.symm hz)) hd
  linarith
private theorem angularTime_strictMono (t : ℝ) : StrictMono (angularTime t) :=
  strictMono_of_hasDerivAt_pos (angularTime_hasDerivAt t) (angularTime_slope_pos t)
private theorem angularTime_identity_left (t : ℝ) {r : ℝ} (hr : r≤angularLeftPulseStart) :
    angularTime t r=r := by rw [angularTime,angularClock_left_identity hr]; ring
private theorem angularTime_identity_right (t : ℝ) {r : ℝ}
    (hr : angularRightPulseStart+tailWidth (-angularPlusOffset)≤r) : angularTime t r=r := by
  rw [angularTime,angularClock_right_identity hr]
  ring
private theorem angularTime_surjective (t : ℝ) : Surjective (angularTime t) := by
  intro y
  let a : ℝ := min y angularLeftPulseStart-1
  let b : ℝ := max y (angularRightPulseStart+tailWidth (-angularPlusOffset))+1
  have ha : a≤angularLeftPulseStart := by dsimp [a]; linarith [min_le_right y angularLeftPulseStart]
  have hb : angularRightPulseStart+tailWidth (-angularPlusOffset)≤b := by
    dsimp [b]
    linarith [le_max_right y (angularRightPulseStart+tailWidth (-angularPlusOffset))]
  have hay : a≤y := by dsimp [a]; linarith [min_le_left y angularLeftPulseStart]
  have hby : y≤b := by dsimp [b]; linarith [le_max_left y (angularRightPulseStart+tailWidth (-angularPlusOffset))]
  have hc : Continuous (angularTime t) :=
    (angularTime_smooth.continuous.comp (continuous_const.prodMk continuous_id))
  have hval : y∈Icc (angularTime t a) (angularTime t b) := by
    rw [angularTime_identity_left t ha,angularTime_identity_right t hb]
    exact ⟨hay,hby⟩
  rcases intermediate_value_Icc (hay.trans hby) hc.continuousOn hval with ⟨r,_,hr⟩
  exact ⟨r,hr⟩
private theorem angularTime_bijective (t : ℝ) : Bijective (angularTime t) :=
  ⟨(angularTime_strictMono t).injective,angularTime_surjective t⟩
private theorem angularTime_initial (r : ℝ) : angularTime 0 r=r := by
  rw [angularTime,tau_zero_of_nonpos (by norm_num : (0:ℝ)≤0)]
  ring
private theorem angularTime_final (r : ℝ) : angularTime 1 r=angularClock r := by
  rw [angularTime,tau_one_of_one_le (by norm_num : (1:ℝ)≤1)]
  ring
private theorem angularTime_axis_neg_one (t : ℝ) : angularTime t (-1)= -1 := by
  rw [angularTime,angularClock_neg_one]
  ring
private theorem angularTime_axis_one (t : ℝ) : angularTime t 1=1 := by
  rw [angularTime,angularClock_one]
  ring

private def angularTimeEquiv (t : ℝ) : ℝ ≃ ℝ := Equiv.ofBijective (angularTime t) (angularTime_bijective t)
private def angularTimeInverse (t y : ℝ) : ℝ := (angularTimeEquiv t).symm y
private theorem angularTime_inverse (t y : ℝ) : angularTime t (angularTimeInverse t y)=y :=
  (angularTimeEquiv t).apply_symm_apply y
private theorem angularTimeInverse_apply (t r : ℝ) : angularTimeInverse t (angularTime t r)=r :=
  (angularTimeEquiv t).symm_apply_apply r

private theorem angularTimeInverse_smooth : ContDiff ℝ ∞
    (fun p : ℝ × ℝ => angularTimeInverse p.1 p.2) := by
  apply contDiff_iff_contDiffAt.mpr
  rintro ⟨t,y⟩
  let s := angularTimeInverse t y
  let f : ℝ × ℝ → ℝ := fun p => angularTime (t+p.1) (s+p.2)-y
  have hf : ContDiff ℝ ∞ f :=
    (angularTime_smooth.comp ((contDiff_const.add contDiff_fst).prodMk
      (contDiff_const.add contDiff_snd))).sub contDiff_const
  let c := (1-tau t)+tau t*angularDensity s
  have hc : 0<c := angularTime_slope_pos t s
  let A : ℝ ≃L[ℝ] ℝ := ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 c hc.ne')
  have hA : ∀ v, fderiv ℝ f (0,0) (0,v)=A v := by
    intro v
    have hp : HasDerivAt (fun z : ℝ => ((0:ℝ),z*v)) (0,v) 0 := by
      simpa using (hasDerivAt_const (0:ℝ) (0:ℝ)).prodMk ((hasDerivAt_id 0).mul_const v)
    have hd := ((hf.differentiable (by simp) (0,0)).hasFDerivAt).comp_hasDerivAt_of_eq
      0 hp (by simp)
    have hline : HasDerivAt (fun z : ℝ => f (0,z*v)) (c*v) 0 := by
      convert ((angularTime_hasDerivAt t s).comp_of_eq 0
        (((hasDerivAt_id 0).mul_const v).const_add s) (by simp)).sub_const y using 1 <;>
        simp [f,c]
    have he := hd.unique hline
    simpa [A,ContinuousLinearEquiv.unitsEquivAut_apply,mul_comm] using he
  obtain ⟨e,he,he0,_,hei⟩ := TripleNormalForms.exists_parameter_preserving_chart hf A hA
  have hf0 : f (0,0)=0 := by simp [f,s,angularTime_inverse]
  have heval : e (0,0)=(0,0) := by rw [he,hf0]
  have het0 : (0,0)∈e.target := heval ▸ e.map_source he0
  let shift : ℝ × ℝ → ℝ × ℝ := fun p => (p.1-t,p.2-y)
  have hshift : ContDiff ℝ ∞ shift :=
    (contDiff_fst.sub contDiff_const).prodMk (contDiff_snd.sub contDiff_const)
  have hshift0 : shift (t,y)=(0,0) := by simp [shift]
  have hlocal : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => s+(e.symm (shift p)).2) (t,y) := by
    have hi := hei.contDiffAt (e.open_target.mem_nhds het0)
    have hi' : ContDiffAt ℝ ∞ e.symm (shift (t,y)) := by rw [hshift0]; exact hi
    have hcomp := hi'.comp (t,y) (hshift.contDiffAt (x:=(t,y)))
    exact contDiffAt_const.add (contDiffAt_snd.comp (t,y) hcomp)
  apply hlocal.congr_of_eventuallyEq
  have hneigh : ∀ᶠ p in 𝓝 (t,y), shift p∈e.target := by
    exact hshift.continuous.continuousAt.preimage_mem_nhds (by rw [hshift0]; exact e.open_target.mem_nhds het0)
  filter_upwards [hneigh] with p hp
  have hinv := e.right_inv hp
  rw [he] at hinv
  have ht : (e.symm (shift p)).1=(shift p).1 := by simpa only using congrArg (fun z : ℝ × ℝ => z.1) hinv
  have hx : f (e.symm (shift p))=(shift p).2 := congrArg (fun z : ℝ × ℝ => z.2) hinv
  have hsol : angularTime p.1 (s+(e.symm (shift p)).2)=p.2 := by
    change angularTime (t+(e.symm (shift p)).1) (s+(e.symm (shift p)).2)-y=p.2-y at hx
    rw [ht] at hx
    dsimp [shift] at hx
    have htadd : t+(p.1-t)=p.1 := by ring
    rw [htadd] at hx
    linarith
  apply (angularTime_strictMono p.1).injective
  rw [angularTime_inverse]
  exact hsol.symm

private def angularTimeDiffeomorph (t : ℝ) : ℝ ≃ₘ[ℝ] ℝ where
  toEquiv := angularTimeEquiv t
  contMDiff_toFun := (angularTime_smooth.comp (contDiff_const.prodMk contDiff_id)).contMDiff
  contMDiff_invFun := (angularTimeInverse_smooth.comp (contDiff_const.prodMk contDiff_id)).contMDiff
private theorem angularTime_native : ContMDiff (𝓘(ℝ,ℝ).prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,ℝ) ∞
    (fun tx : ℝ × ℝ => angularTime tx.1 tx.2) := by
  have hp : ContMDiff (𝓘(ℝ,ℝ).prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,ℝ × ℝ) ∞
      (fun tx : ℝ × ℝ => (tx.1,tx.2)) :=
    (contMDiff_prod_module_iff _).mpr ⟨contMDiff_fst,contMDiff_snd⟩
  exact angularTime_smooth.comp_contMDiff hp
private theorem angularTimeInverse_native : ContMDiff (𝓘(ℝ,ℝ).prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,ℝ) ∞
    (fun tx : ℝ × ℝ => angularTimeInverse tx.1 tx.2) := by
  have hp : ContMDiff (𝓘(ℝ,ℝ).prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,ℝ × ℝ) ∞
      (fun tx : ℝ × ℝ => (tx.1,tx.2)) :=
    (contMDiff_prod_module_iff _).mpr ⟨contMDiff_fst,contMDiff_snd⟩
  exact angularTimeInverse_smooth.comp_contMDiff hp
private theorem angularTimeInverse_hasDerivAt (t y : ℝ) : HasDerivAt (angularTimeInverse t)
    (((1-tau t)+tau t*angularDensity (angularTimeInverse t y))⁻¹) y := by
  exact (angularTime_hasDerivAt t (angularTimeInverse t y)).of_local_left_inverse
    (angularTimeInverse_smooth.continuous.comp (continuous_const.prodMk continuous_id)).continuousAt
    (angularTime_slope_pos t (angularTimeInverse t y)).ne'
    (Eventually.of_forall (angularTime_inverse t))
private theorem angularTimeInverse_initial (y : ℝ) : angularTimeInverse 0 y=y := by
  have h:=angularTime_inverse 0 y
  rw [angularTime_initial] at h
  exact h
private theorem angularTimeInverse_final (y : ℝ) : angularTimeInverse 1 y=angularInverse y := by
  apply angularClock_strictMono.injective
  rw [angularClock_angularInverse]
  have h:=angularTime_inverse 1 y
  rwa [angularTime_final] at h

private theorem qInverse_strictMono : StrictMono qInverse := by
  intro x y hxy
  apply q_strictMono.lt_iff_lt.mp
  rwa [q_qInverse,q_qInverse]
private theorem qInverse_hasDerivAt (y : ℝ) : HasDerivAt qInverse ((qDensity (qInverse y))⁻¹) y :=
  RegularArcClock.speedClockDiffeomorph_symm_hasDerivAt qDensity qDensity_smooth qDensity_pos qDensity_compact 0 y
private theorem qInverse_deriv_pos (y : ℝ) : 0<deriv qInverse y := by
  rw [(qInverse_hasDerivAt y).deriv]
  exact inv_pos.mpr (qDensity_pos _)

private def radialCircle (u r : ℝ) : ℝ :=
  (qInverse (u*((1+r)/2)))^2+(qInverse (u*((1-r)/2)))^2
private def radialCircleSlope (u r : ℝ) : ℝ :=
  2*qInverse (u*((1+r)/2))*(qDensity (qInverse (u*((1+r)/2))))⁻¹*((1+r)/2)+
  2*qInverse (u*((1-r)/2))*(qDensity (qInverse (u*((1-r)/2))))⁻¹*((1-r)/2)
private theorem radialCircle_smooth : ContDiff ℝ ∞ (fun p : ℝ × ℝ => radialCircle p.1 p.2) :=
  ((qInverse_smooth.comp (contDiff_fst.mul ((contDiff_const.add contDiff_snd).div_const 2))).pow 2).add
    ((qInverse_smooth.comp (contDiff_fst.mul ((contDiff_const.sub contDiff_snd).div_const 2))).pow 2)
private theorem radialCircle_zero (r : ℝ) : radialCircle 0 r=0 := by simp [radialCircle,qInverse_zero]
private theorem radialCircle_hasDerivAt (u r : ℝ) : HasDerivAt (fun x : ℝ => radialCircle x r) (radialCircleSlope u r) u := by
  have ha := (qInverse_hasDerivAt (u*((1+r)/2))).comp_of_eq u
    ((hasDerivAt_id u).mul_const ((1+r)/2)) (by simp)
  have hb := (qInverse_hasDerivAt (u*((1-r)/2))).comp_of_eq u
    ((hasDerivAt_id u).mul_const ((1-r)/2)) (by simp)
  convert (ha.pow 2).fun_add (hb.pow 2) using 1
  · funext x
    rfl
  · norm_num [radialCircleSlope]
    ring

private theorem radialCircle_term_pos {u a : ℝ} (hu : 0<u) (ha : a≠0) :
    0<2*qInverse (u*a)*(qDensity (qInverse (u*a)))⁻¹*a := by
  have hw : 0<(qDensity (qInverse (u*a)))⁻¹ := inv_pos.mpr (qDensity_pos _)
  have hm : 0<qInverse (u*a)*a := by
    by_cases hapos : 0<a
    · have hq : 0<qInverse (u*a) := by
        have h := qInverse_strictMono (mul_pos hu hapos)
        simpa only [qInverse_zero] using h
      exact mul_pos hq hapos
    · have haneg : a<0 := lt_of_le_of_ne (le_of_not_gt hapos) ha
      have hq : qInverse (u*a)<0 := by
        have h := qInverse_strictMono (mul_neg_of_pos_of_neg hu haneg)
        simpa only [qInverse_zero] using h
      exact mul_pos_of_neg_of_neg hq haneg
  have he : 2*qInverse (u*a)*(qDensity (qInverse (u*a)))⁻¹*a=
      2*(qInverse (u*a)*a)*(qDensity (qInverse (u*a)))⁻¹ := by ring
  rw [he]
  positivity
private theorem radialCircle_term_nonneg {u a : ℝ} (hu : 0<u) :
    0≤2*qInverse (u*a)*(qDensity (qInverse (u*a)))⁻¹*a := by
  by_cases ha : a=0
  · simp [ha]
  · exact (radialCircle_term_pos hu ha).le
private theorem radialCircleSlope_pos {u : ℝ} (hu : 0<u) (r : ℝ) : 0<radialCircleSlope u r := by
  by_cases ha : (1+r)/2=0
  · have hb : (1-r)/2≠0 := by intro h; linarith
    exact add_pos_of_nonneg_of_pos (radialCircle_term_nonneg hu) (radialCircle_term_pos hu hb)
  · exact add_pos_of_pos_of_nonneg (radialCircle_term_pos hu ha) (radialCircle_term_nonneg hu)
private theorem radialCircle_strictMonoOn (r : ℝ) : StrictMonoOn (fun u : ℝ => radialCircle u r) (Ici 0) := by
  apply strictMonoOn_of_deriv_pos (convex_Ici _) ((radialCircle_smooth.comp
    (contDiff_id.prodMk contDiff_const)).continuous.continuousOn)
  intro u hu
  change 0<deriv (fun x : ℝ => radialCircle x r) u
  rw [(radialCircle_hasDerivAt u r).deriv]
  apply radialCircleSlope_pos
  simpa only [interior_Ici,mem_Ioi] using hu
private theorem q_five_pos : 0<q 5 := by
  have h:=q_strictMono (by norm_num : (0:ℝ)<5)
  simpa only [q_zero] using h
private theorem radialCircle_upper (r : ℝ) : 25≤radialCircle (2*q 5) r := by
  by_cases hr : 0≤r
  · have ha : q 5≤(2*q 5)*((1+r)/2) := by nlinarith [mul_nonneg q_five_pos.le hr]
    have hq : 5≤qInverse ((2*q 5)*((1+r)/2)) := by
      have h:=qInverse_strictMono.monotone ha
      rwa [qInverse_q] at h
    unfold radialCircle
    nlinarith [sq_nonneg (qInverse ((2*q 5)*((1-r)/2)))]
  · have ha : q 5≤(2*q 5)*((1-r)/2) := by nlinarith [mul_nonneg q_five_pos.le (neg_nonneg.mpr (lt_of_not_ge hr).le)]
    have hq : 5≤qInverse ((2*q 5)*((1-r)/2)) := by
      have h:=qInverse_strictMono.monotone ha
      rwa [qInverse_q] at h
    unfold radialCircle
    nlinarith [sq_nonneg (qInverse ((2*q 5)*((1+r)/2)))]
private theorem radialCircle_root_exists (r : ℝ) :
    ∃ u : ℝ, 0<u ∧ u≤2*q 5 ∧ radialCircle u r=25 := by
  have hc : Continuous (fun u : ℝ => radialCircle u r) :=
    radialCircle_smooth.continuous.comp (continuous_id.prodMk continuous_const)
  have hlevel : (25:ℝ)∈Icc (radialCircle 0 r) (radialCircle (2*q 5) r) :=
    ⟨by rw [radialCircle_zero]; norm_num,radialCircle_upper r⟩
  obtain ⟨u,hu,he⟩ := intermediate_value_Icc (mul_nonneg (by norm_num : (0:ℝ)≤2) q_five_pos.le) hc.continuousOn hlevel
  have hpos : 0<u := by
    by_contra h
    have hu0 : u=0 := le_antisymm (le_of_not_gt h) hu.1
    rw [hu0] at he
    change radialCircle 0 r=25 at he
    rw [radialCircle_zero] at he
    norm_num at he
  exact ⟨u,hpos,hu.2,he⟩
private def Uc (r : ℝ) : ℝ := (radialCircle_root_exists r).choose
private theorem Uc_pos (r : ℝ) : 0<Uc r := (radialCircle_root_exists r).choose_spec.1
private theorem Uc_upper (r : ℝ) : Uc r≤2*q 5 := (radialCircle_root_exists r).choose_spec.2.1
private theorem Uc_spec (r : ℝ) : radialCircle (Uc r) r=25 := (radialCircle_root_exists r).choose_spec.2.2
private theorem Uc_unique {u r : ℝ} (hu : 0<u) (he : radialCircle u r=25) : u=Uc r :=
  (radialCircle_strictMonoOn r).injOn hu.le (Uc_pos r).le (he.trans (Uc_spec r).symm)
private theorem radialCircle_lt_iff {u r : ℝ} (hu : 0<u) : radialCircle u r<25 ↔ u<Uc r := by
  rw [← Uc_spec r]
  exact (radialCircle_strictMonoOn r).lt_iff_lt hu.le (Uc_pos r).le
private theorem Uc_axes : Uc (-1)=q 5 ∧ Uc 1=q 5 := by
  constructor
  · symm
    apply Uc_unique q_five_pos
    norm_num [radialCircle,qInverse_zero,qInverse_q]
  · symm
    apply Uc_unique q_five_pos
    norm_num [radialCircle,qInverse_zero,qInverse_q]

private theorem Uc_smooth : ContDiff ℝ ∞ Uc := by
  apply contDiff_iff_contDiffAt.mpr
  intro r0
  let u0:=Uc r0
  let f : ℝ × ℝ → ℝ := fun p => radialCircle (u0+p.2) (r0+p.1)-25
  have hf : ContDiff ℝ ∞ f :=
    (radialCircle_smooth.comp ((contDiff_const.add contDiff_snd).prodMk
      (contDiff_const.add contDiff_fst))).sub contDiff_const
  let c:=radialCircleSlope u0 r0
  have hc : 0<c := radialCircleSlope_pos (Uc_pos r0) r0
  let A : ℝ ≃L[ℝ] ℝ := ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 c hc.ne')
  have hA : ∀ v, fderiv ℝ f (0,0) (0,v)=A v := by
    intro v
    have hp : HasDerivAt (fun z : ℝ => ((0:ℝ),z*v)) (0,v) 0 := by
      simpa using (hasDerivAt_const (0:ℝ) (0:ℝ)).prodMk ((hasDerivAt_id 0).mul_const v)
    have hd := ((hf.differentiable (by simp) (0,0)).hasFDerivAt).comp_hasDerivAt_of_eq 0 hp (by simp)
    have hline : HasDerivAt (fun z : ℝ => f (0,z*v)) (c*v) 0 := by
      convert ((radialCircle_hasDerivAt u0 r0).comp_of_eq 0
        (((hasDerivAt_id 0).mul_const v).const_add u0) (by simp)).sub_const 25 using 1 <;>
        simp [f,c]
    have he:=hd.unique hline
    simpa [A,ContinuousLinearEquiv.unitsEquivAut_apply,mul_comm] using he
  obtain ⟨e,he,he0,_,hei⟩ := TripleNormalForms.exists_parameter_preserving_chart hf A hA
  have hf0 : f (0,0)=0 := by simp [f,u0,Uc_spec]
  have heval : e (0,0)=(0,0) := by rw [he,hf0]
  have het0 : (0,0)∈e.target := heval ▸ e.map_source he0
  have heinv0 : e.symm (0,0)=(0,0) := by
    calc e.symm (0,0)=e.symm (e (0,0)) := congrArg e.symm heval.symm
         _=(0,0) := e.left_inv he0
  let shift : ℝ → ℝ × ℝ := fun r => (r-r0,0)
  have hshift : ContDiff ℝ ∞ shift := (contDiff_id.sub contDiff_const).prodMk contDiff_const
  have hshift0 : shift r0=(0,0) := by simp [shift]
  let candidate : ℝ → ℝ := fun r => u0+(e.symm (shift r)).2
  have hlocal : ContDiffAt ℝ ∞ candidate r0 := by
    have hi : ContDiffAt ℝ ∞ e.symm (shift r0) := by rw [hshift0]; exact hei.contDiffAt (e.open_target.mem_nhds het0)
    exact contDiffAt_const.add (contDiffAt_snd.comp r0 (hi.comp r0 hshift.contDiffAt))
  have hvalue : candidate r0=u0 := by simp [candidate,hshift0,heinv0]
  have hpositive : ∀ᶠ r in 𝓝 r0,0<candidate r := by
    apply hlocal.continuousAt.preimage_mem_nhds
    apply isOpen_Ioi.mem_nhds
    change 0<candidate r0
    rw [hvalue]
    exact Uc_pos r0
  have htarget : ∀ᶠ r in 𝓝 r0,shift r∈e.target := by
    exact hshift.continuous.continuousAt.preimage_mem_nhds (by rw [hshift0]; exact e.open_target.mem_nhds het0)
  apply hlocal.congr_of_eventuallyEq
  filter_upwards [hpositive,htarget] with r hpos htarg
  have hinv:=e.right_inv htarg
  rw [he] at hinv
  have ht : (e.symm (shift r)).1=(shift r).1 := by simpa only using congrArg (fun z : ℝ × ℝ => z.1) hinv
  have hx : f (e.symm (shift r))=0 := by simpa [shift] using congrArg (fun z : ℝ × ℝ => z.2) hinv
  have hsol : radialCircle (candidate r) r=25 := by
    change radialCircle (u0+(e.symm (shift r)).2) (r0+(e.symm (shift r)).1)-25=0 at hx
    rw [ht] at hx
    dsimp [shift] at hx
    have hradd : r0+(r-r0)=r := by ring
    rw [hradd] at hx
    change radialCircle (u0+(e.symm (shift r)).2) r=25
    linarith
  exact (Uc_unique hpos hsol).symm
private theorem radialCircle_reflect (u r : ℝ) : radialCircle u (-r)=radialCircle u r := by
  simp [radialCircle,sub_eq_add_neg,add_comm]
private theorem Uc_reflect (r : ℝ) : Uc (-r)=Uc r := by
  apply Uc_unique (Uc_pos (-r))
  rw [← radialCircle_reflect,Uc_spec]
private theorem radialCircle_explicitDiagonal {s : ℝ} (hs : s∈Icc (-11:ℝ) 11) :
    radialCircle (Um s) (Rm s)=s^2+(s-explicitCutoff s/4)^2 := by
  have hU:Um s≠0 := (Um_pos hs).ne'
  have hplus : Um s*((1+Rm s)/2)=q s := by
    unfold Rm
    field_simp [hU]
    unfold Um
    ring
  have hminus : Um s*((1-Rm s)/2)=q (explicitTheta s) := by
    unfold Rm
    field_simp [hU]
    unfold Um
    ring
  rw [radialCircle,hplus,hminus,qInverse_q,qInverse_q]
  unfold explicitTheta
  ring

private def modelCutClock : ℝ := 5/Real.sqrt 2
private theorem modelCutClock_bounds : 2<modelCutClock ∧ modelCutClock<4 := by
  have hs : 0<Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have he : (Real.sqrt 2)^2=2 := Real.sq_sqrt (by norm_num)
  have hlo : 1<Real.sqrt 2 := by nlinarith
  have hhi : Real.sqrt 2<2 := by nlinarith
  unfold modelCutClock
  constructor
  · apply (lt_div_iff₀ hs).mpr
    nlinarith
  · apply (div_lt_iff₀ hs).mpr
    nlinarith
private theorem modelCutClock_sq : modelCutClock^2=25/2 := by
  unfold modelCutClock
  rw [div_pow,Real.sq_sqrt (by norm_num : (0:ℝ)≤2)]
  norm_num
private theorem modelCutClock_closed : modelCutClock∈Icc (-10:ℝ) 10 ∧ -modelCutClock∈Icc (-10:ℝ) 10 := by
  constructor <;> constructor <;> linarith [modelCutClock_bounds.1,modelCutClock_bounds.2]
private theorem explicitDiagonal_norm_central {s : ℝ} (hs : |s|≤3/2) :
    s^2+(s-explicitCutoff s/4)^2≤85/16 := by
  have hb:=abs_le.mp hs
  have h0:=explicitCutoff_nonneg s
  have h1:=explicitCutoff_le_one s
  have hy : |s-explicitCutoff s/4|≤7/4 := abs_le.mpr ⟨by linarith [hb.1],by linarith [hb.2]⟩
  have hx2 : s^2≤(3/2:ℝ)^2 := by
    have hprod:=mul_nonpos_of_nonpos_of_nonneg (show s-3/2≤0 by linarith [hb.2])
      (show 0≤s+3/2 by linarith [hb.1])
    nlinarith
  have hy2 : (s-explicitCutoff s/4)^2≤(7/4:ℝ)^2 := by
    have hb':=abs_le.mp hy
    have hprod:=mul_nonpos_of_nonpos_of_nonneg (show s-explicitCutoff s/4-7/4≤0 by linarith [hb'.2])
      (show 0≤s-explicitCutoff s/4+7/4 by linarith [hb'.1])
    nlinarith
  nlinarith
private theorem explicitDiagonal_norm_outer {s : ℝ} (hs : 3/2≤|s|) :
    s^2+(s-explicitCutoff s/4)^2=2*s^2 := by rw [explicitCutoff_zero hs]; ring
private theorem radialCircle_modelCuts :
    radialCircle (Um modelCutClock) (Rm modelCutClock)=25 ∧
    radialCircle (Um (-modelCutClock)) (Rm (-modelCutClock))=25 := by
  have hp : 3/2≤|modelCutClock| := by rw [abs_of_pos (by linarith [modelCutClock_bounds.1])]; linarith [modelCutClock_bounds.1]
  have hn : 3/2≤|-modelCutClock| := by simpa only [abs_neg] using hp
  constructor
  · rw [radialCircle_explicitDiagonal ⟨by linarith [modelCutClock_closed.1.1],by linarith [modelCutClock_closed.1.2]⟩,
      explicitDiagonal_norm_outer hp,modelCutClock_sq]
    norm_num
  · rw [radialCircle_explicitDiagonal ⟨by linarith [modelCutClock_closed.2.1],by linarith [modelCutClock_closed.2.2]⟩,
      explicitDiagonal_norm_outer hn,neg_sq,modelCutClock_sq]
    norm_num
private theorem radialCircle_modelRoot_iff {s : ℝ} (hs : s∈Icc (-11:ℝ) 11) :
    radialCircle (Um s) (Rm s)=25 ↔ s=modelCutClock ∨ s= -modelCutClock := by
  constructor
  · intro he
    have heq:=radialCircle_explicitDiagonal hs
    rw [he] at heq
    by_cases hcenter : |s|≤3/2
    · have hsmall:=explicitDiagonal_norm_central hcenter
      linarith
    have houter:=explicitDiagonal_norm_outer (le_of_not_ge hcenter)
    have hs2 : s^2=modelCutClock^2 := by rw [modelCutClock_sq]; linarith
    exact sq_eq_sq_iff_eq_or_eq_neg.mp hs2
  · rintro (rfl|rfl)
    · exact radialCircle_modelCuts.1
    · exact radialCircle_modelCuts.2
private theorem Uc_modelCuts : Uc (Rm modelCutClock)=Um modelCutClock ∧
    Uc (Rm (-modelCutClock))=Um (-modelCutClock) := by
  constructor
  · exact (Uc_unique (Um_pos ⟨by linarith [modelCutClock_closed.1.1],by linarith [modelCutClock_closed.1.2]⟩) radialCircle_modelCuts.1).symm
  · exact (Uc_unique (Um_pos ⟨by linarith [modelCutClock_closed.2.1],by linarith [modelCutClock_closed.2.2]⟩) radialCircle_modelCuts.2).symm
private def targetCutY : ℝ := 1/4+1/(16*Real.sqrt 2)
private theorem targetCutY_bounds : 1/4<targetCutY ∧ targetCutY<3/10 := by
  have hs : 0<Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have he : (Real.sqrt 2)^2=2 := Real.sq_sqrt (by norm_num)
  have hlo : 5/4<Real.sqrt 2 := by nlinarith
  unfold targetCutY
  constructor
  · have h : 0<1/(16*Real.sqrt 2) := by positivity
    linarith
  · have h : 1/(16*Real.sqrt 2)<1/20 := (div_lt_div_iff₀ (by positivity) (by norm_num)).mpr (by nlinarith)
    linarith
private theorem targetSourceClock_modelCuts :
    targetSourceClock modelCutClock=targetCutY ∧ targetSourceClock (-modelCutClock)= -targetCutY := by
  constructor
  · change 2*clock 1 modelCutClock-35=targetCutY
    rw [clock_right 1 modelCutClock_bounds.1.le]
    norm_num [clockOffset,clockEpsilon,densityCoefficient,targetCutY,modelCutClock]
    field_simp
    ring
  · change 2*clock 1 (-modelCutClock)-35= -targetCutY
    rw [clock_left 1 (by linarith [modelCutClock_bounds.1])]
    norm_num [clockOffset,clockEpsilon,targetCutY,modelCutClock]
    field_simp
    ring
private theorem targetRadialClock_modelCuts : targetRadialClock modelCutClock=radialClock targetCutY ∧
    targetRadialClock (-modelCutClock)= -radialClock targetCutY := by
  constructor
  · rw [targetRadialClock,targetSourceClock_modelCuts.1]
  · rw [targetRadialClock,targetSourceClock_modelCuts.2,radialClock_reflect]
private theorem angularClock_modelCuts : angularClock (Rm modelCutClock)=radialClock targetCutY ∧
    angularClock (Rm (-modelCutClock))= -radialClock targetCutY := by
  constructor
  · exact (angularClock_model_actual modelCutClock_closed.1).trans
      ((targetRadialClock_actual modelCutClock_closed.1).symm.trans targetRadialClock_modelCuts.1)
  · exact (angularClock_model_actual modelCutClock_closed.2).trans
      ((targetRadialClock_actual modelCutClock_closed.2).symm.trans targetRadialClock_modelCuts.2)

private theorem xTpos_complement (y : ℝ) : xTpos (1/2-y)=xMpos y := by
  unfold xTpos xMpos
  rw [show 2*(1/2-y)=1-2*y by ring,tau_reflect]
  rw [show Real.pi*(1-tau (2*y))=Real.pi-Real.pi*tau (2*y) by ring,Real.cos_pi_sub]
  ring
private theorem physicalH_gt_complement {y : ℝ} (hy : y∈Ioc (1/4:ℝ) Ystar) :
    1/2-y<physicalH y := by
  have hY : |y|≤Ystar := by rw [abs_of_pos (by linarith [hy.1])]; exact hy.2
  have hhalf : 0≤1/2-y := by norm_num [Ystar] at *; linarith [hy.2]
  have hσ := sigma_strictMonoOn hhalf (show 0≤y by linarith [hy.1]) (by linarith [hy.1])
  have hx : mu y<xiT (1/2-y) := by
    rw [mu_eq_pos (show 0≤y by linarith [hy.1])]
    unfold muPos xiT
    rw [xTpos_complement]
    nlinarith [mul_pos e_pos (sub_pos.mpr hσ)]
  have hH:=physicalH_between hY
  have hspec:=physicalH_inverse_spec hY
  by_contra h
  have horder:=xiT_strictAntiOn.antitoneOn (show 0≤physicalH y by linarith [hH.1]) hhalf (le_of_not_gt h)
  rw [hspec] at horder
  exact (not_le_of_gt hx) horder
private theorem physicalH_strictAntiOn_outer : StrictAntiOn physicalH (Icc (1/4:ℝ) Ystar) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _) physicalH_smooth.continuous.continuousOn
  exact fun y hy => physicalH_deriv_nonpos_outer (interior_subset hy)
private def targetCutRadial : ℝ := radialClock targetCutY
private theorem targetCutY_radial_domain : |targetCutY|≤radialInner := by
  rw [abs_of_pos (by linarith [targetCutY_bounds.1])]
  norm_num [radialInner]
  linarith [targetCutY_bounds.2]
private theorem targetCutRadial_formula : targetCutRadial=targetCutY/physicalH targetCutY := by
  rw [targetCutRadial,radialClock_actual targetCutY_radial_domain]
  rfl
private theorem targetCutRadial_bounds : 1<targetCutRadial ∧ targetCutRadial<3/2 := by
  have hY : |targetCutY|≤Ystar := (targetCutY_radial_domain.trans radial_radii.2.2.1.le).trans radial_radii.2.2.2.le
  have hpos : 0<physicalH targetCutY := (physicalH_between hY).1.trans' (by norm_num)
  have hH : physicalH targetCutY<1/4 := by
    have h:=physicalH_strictAntiOn_outer (by norm_num [Ystar] : (1/4:ℝ)∈Icc (1/4) Ystar)
      ⟨targetCutY_bounds.1.le,by norm_num [Ystar] at *; linarith [targetCutY_bounds.2]⟩ targetCutY_bounds.1
    rwa [physicalH_quarter] at h
  have hc:=physicalH_gt_complement ⟨targetCutY_bounds.1,by norm_num [Ystar] at *; linarith [targetCutY_bounds.2]⟩
  rw [targetCutRadial_formula]
  constructor
  · exact (lt_div_iff₀ hpos).mpr (by linarith [targetCutY_bounds.1])
  · exact (div_lt_iff₀ hpos).mpr (by nlinarith [targetCutY_bounds.2])
private theorem angularClock_two_cuts :
    angularClock (Rm modelCutClock)=targetCutRadial ∧
    angularClock (Rm (-modelCutClock))= -targetCutRadial := angularClock_modelCuts

private theorem radialInverse_reflect (r : ℝ) : radialInverse (-r)= -radialInverse r := by
  apply radialClock_strictMono.injective
  rw [radialClock_radialInverse,radialClock_reflect,radialClock_radialInverse]
private theorem radialClock_right_affine {y : ℝ} (hy : radialOuter≤y) :
    radialClock y=radialClock radialOuter+(y-radialOuter) := by
  have hc:=radialDensity_smooth.continuous
  have hint:=intervalIntegral.integral_add_adjacent_intervals (μ:=volume)
    (hc.intervalIntegrable 0 radialOuter) (hc.intervalIntegrable radialOuter y)
  have htail : (∫ z in radialOuter..y,radialDensity z)=y-radialOuter := by
    rw [intervalIntegral.integral_congr (g:=fun _ => (1:ℝ))]
    · simp
    · intro z hz
      have hlo : radialOuter≤z := by simpa [min_eq_left hy] using hz.1
      exact radialDensity_zero_tail (hlo.trans (le_abs_self z))
  rw [htail] at hint
  unfold radialClock RegularArcClock.speedClock
  linarith
private theorem radialClock_abs_lower (y : ℝ) : |y|-radialOuter≤|radialClock y| := by
  have houter : 0<radialOuter := by linarith [radial_radii.1,radial_radii.2.2.1]
  have hrad : 0<radialClock radialOuter := by
    have h:=radialClock_strictMono houter
    simpa only [radialClock_zero] using h
  have hpos (x : ℝ) (hx : 0≤x) : x-radialOuter≤radialClock x := by
    by_cases hlarge : radialOuter≤x
    · rw [radialClock_right_affine hlarge]
      linarith
    · have hnonneg : 0≤radialClock x := by
        have h:=radialClock_strictMono.monotone hx
        simpa only [radialClock_zero] using h
      linarith [lt_of_not_ge hlarge]
  by_cases hy : 0≤y
  · have hnonneg : 0≤radialClock y := by
      have h:=radialClock_strictMono.monotone hy
      simpa only [radialClock_zero] using h
    simpa only [abs_of_nonneg hy,abs_of_nonneg hnonneg] using hpos y hy
  · have hn:=hpos (-y) (neg_nonneg.mpr (lt_of_not_ge hy).le)
    rw [radialClock_reflect] at hn
    have hneg : radialClock y≤0 := by
      have h:=radialClock_strictMono.monotone (lt_of_not_ge hy).le
      simpa only [radialClock_zero] using h
    simpa only [abs_of_neg (lt_of_not_ge hy),abs_of_nonpos hneg] using hn
private theorem radialInverse_abs_bound (r : ℝ) : |radialInverse r|≤|r|+radialOuter := by
  have h:=radialClock_abs_lower (radialInverse r)
  rw [radialClock_radialInverse] at h
  linarith
private theorem sigma_abs_upper (y : ℝ) : sigma y≤|y|+1 := by
  have hs:=sigma_sq y
  have hpos:=sigma_pos y
  have ha:=abs_nonneg y
  have he : |y|^2=y^2 := sq_abs y
  nlinarith
private theorem Ut_smooth : ContDiff ℝ ∞ Ut := mu_smooth.sub contDiff_const
private def AtRaw (r : ℝ) : ℝ := Ut (radialInverse r)
private theorem AtRaw_smooth : ContDiff ℝ ∞ AtRaw := Ut_smooth.comp radialInverse_smooth
private theorem AtRaw_reflect (r : ℝ) : AtRaw (-r)=AtRaw r := by
  unfold AtRaw Ut
  rw [radialInverse_reflect,mu_reflect]
private theorem AtRaw_gt_four {r : ℝ} (hr : |r|≤6) : 4<AtRaw r := by
  have hy:=radialInverse_abs_bound r
  have hs:=sigma_abs_upper (radialInverse r)
  have hx : 2≤xMeven (radialInverse r) := by
    unfold xMeven
    linarith [Real.cos_le_one (Real.pi*(tau (2*radialInverse r)+tau (-2*radialInverse r)))]
  have hσ : sigma (radialInverse r)-1≤7 := by norm_num [radialOuter] at hy; linarith
  have hprod:=mul_le_mul_of_nonneg_left hσ e_pos.le
  change 4<mu (radialInverse r)-b
  unfold mu b
  nlinarith [e_le_one_thousandth]
private def AtCutoff (r : ℝ) : ℝ := tau ((36-r^2)/11)
private def At (r : ℝ) : ℝ := AtCutoff r*AtRaw r+(1-AtCutoff r)*5
private theorem AtCutoff_smooth : ContDiff ℝ ∞ AtCutoff := by unfold AtCutoff tau; fun_prop
private theorem AtCutoff_zero {r : ℝ} (hr : 6≤|r|) : AtCutoff r=0 := by
  apply tau_zero_of_nonpos
  have hsq : 36≤r^2 := by nlinarith [sq_abs r,abs_nonneg r]
  exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by norm_num)
private theorem AtCutoff_one {r : ℝ} (hr : |r|≤5) : AtCutoff r=1 := by
  apply tau_one_of_one_le
  have hsq : r^2≤25 := by
    have hprod:=mul_nonpos_of_nonpos_of_nonneg (show |r|-5≤0 by linarith) (by positivity : 0≤|r|+5)
    nlinarith [sq_abs r]
  exact (le_div_iff₀ (by norm_num : (0:ℝ)<11)).mpr (by linarith)
private theorem At_smooth : ContDiff ℝ ∞ At :=
  (AtCutoff_smooth.mul AtRaw_smooth).add ((contDiff_const.sub AtCutoff_smooth).mul contDiff_const)
private theorem At_gt_four (r : ℝ) : 4<At r := by
  have h0 : 0≤AtCutoff r := Real.smoothTransition.nonneg _
  have h1 : AtCutoff r≤1 := Real.smoothTransition.le_one _
  by_cases hz : AtCutoff r=0
  · norm_num [At,hz]
  have hr : |r|<6 := by
    by_contra h
    exact hz (AtCutoff_zero (le_of_not_gt h))
  have hraw:=AtRaw_gt_four hr.le
  have hprod:=mul_nonneg h0 (sub_pos.mpr hraw).le
  unfold At
  by_cases hfull : AtCutoff r=1
  · rw [hfull]
    linarith
  · have htail:=sub_pos.mpr (lt_of_le_of_ne h1 hfull)
    nlinarith
private theorem At_actual {r : ℝ} (hr : |r|≤5) : At r=Ut (radialInverse r) := by simp [At,AtCutoff_one hr,AtRaw]
private theorem At_reflect (r : ℝ) : At (-r)=At r := by simp [At,AtCutoff,AtRaw_reflect]
private theorem At_axes : At (-1)=q (1/4) ∧ At 1=q (1/4) := by
  have hinv : radialInverse 1=1/4 := by
    calc radialInverse 1=radialInverse (radialClock (1/4)) := congrArg radialInverse radialClock_quarter.symm
         _=1/4 := radialInverse_radialClock _
  have hu : Ut (1/4)=q (1/4) := by
    unfold Ut
    rw [mu_eq_pos (by norm_num : (0:ℝ)≤1/4)]
    unfold muPos
    rw [xMpos_quarter,q_quarter]
    unfold b
    ring
  constructor
  · rw [At_reflect,At_actual (by norm_num : |(1:ℝ)|≤5),hinv,hu]
  · rw [At_actual (by norm_num : |(1:ℝ)|≤5),hinv,hu]

private def Uout : ℝ := 23/4+c0-e*(sigma 1-1)
private theorem e_lt_guardRadial : e<guardRadial := by
  have h:=e_le_guard 6
  change e≤(1/4)*guardRadial at h
  linarith [guardRadial_pos]
private theorem e_lt_guardUpper : e<guardUpper := by
  have h:=e_le_guard 7
  change e≤(1/4)*guardUpper at h
  linarith [guardUpper_pos]
private theorem e_lt_guardQGap : e<guardQGap := by
  have h:=e_le_guard 5
  change e≤(1/4)*guardQGap at h
  linarith [guardQGap_pos]
private theorem xMpos_three_eighths : xMpos (3/8:ℝ)=3+c0 := by
  rw [← xTpos_complement]
  norm_num [xTpos,c0]
private theorem T_five : T 5=![3+c1,3/16] := by
  have hf : fT 5=109/32 := by
    rw [fT,clock_right 0 (by norm_num : (2:ℝ)≤5)]
    norm_num [clockOffset,clockEpsilon,densityCoefficient]
  rw [T,hf,p_Lupper_even (by norm_num : (109/32:ℝ)∈Icc 3 4)]
  norm_num
  rw [xTeven_eq_pos (by norm_num : (0:ℝ)≤3/16)]
  norm_num [xTpos,c1]
private theorem q_five_formula : q 5=23/4+c1-e*(sigma (3/16)-1) := by
  rw [q_T_coordinates (by norm_num : (5:ℝ)∈Icc (-11) 11),T_five]
  simp [b]
  ring
private theorem q_five_gt_twenty_three_quarters : (23/4:ℝ)<q 5 := by
  have hs : sigma (3/16:ℝ)-1≤1 := by nlinarith [sigma_sq (3/16:ℝ),sigma_pos (3/16:ℝ)]
  have hm:=mul_le_mul_of_nonneg_left hs e_pos.le
  rw [q_five_formula]
  linarith [c1_gt_half,e_le_one_thousandth]
private theorem q_five_lt_Uout : q 5<Uout := by
  have hσ : 0<sigma 1-sigma (3/16) := sub_pos.mpr (sigma_strictMonoOn (by norm_num) (by norm_num) (by norm_num))
  have he : e*(2*(sigma 1-sigma (3/16)))<c0-c1 := by
    exact (lt_div_iff₀ (mul_pos (by norm_num) hσ)).mp e_lt_guardQGap
  rw [q_five_formula]
  unfold Uout
  nlinarith [c1_lt_c0]
private theorem mu_radial_guard : xiT (7/40:ℝ)<mu (7/20:ℝ) := by
  have hσ : 0<sigma (7/20:ℝ)-sigma (7/40) :=
    sub_pos.mpr (sigma_strictMonoOn (by norm_num) (by norm_num) (by norm_num))
  have he : e*(2*(sigma (7/20:ℝ)-sigma (7/40)))<xTpos (3/20)-xTpos (7/40) :=
    (lt_div_iff₀ (mul_pos (by norm_num) hσ)).mp e_lt_guardRadial
  have hx : xTpos (7/40:ℝ)<xTpos (3/20) := xTpos_strictAntiOn (by norm_num) (by norm_num) (by norm_num)
  rw [mu_eq_pos (by norm_num : (0:ℝ)≤7/20)]
  unfold muPos xiT
  rw [← xTpos_complement (7/20)]
  norm_num
  nlinarith
private theorem physicalH_seven_twentieths_lt : physicalH (7/20:ℝ)<7/40 := by
  have hH:=physicalH_between (by norm_num [Ystar] : |(7/20:ℝ)|≤Ystar)
  have hspec:=physicalH_inverse_spec (by norm_num [Ystar] : |(7/20:ℝ)|≤Ystar)
  by_contra h
  have horder:=xiT_strictAntiOn.antitoneOn (by norm_num : (0:ℝ)≤7/40)
    (show 0≤physicalH (7/20) by linarith [hH.1]) (le_of_not_gt h)
  rw [hspec] at horder
  exact (not_le_of_gt mu_radial_guard) horder
private theorem radialClock_seven_twentieths_gt_two : (2:ℝ)<radialClock (7/20) := by
  rw [radialClock_actual (by norm_num [radialInner] : |(7/20:ℝ)|≤radialInner),rphys]
  have hpos : 0<physicalH (7/20:ℝ) := by
    linarith [(physicalH_between (by norm_num [Ystar] : |(7/20:ℝ)|≤Ystar)).1]
  exact (lt_div_iff₀ hpos).mpr (by linarith [physicalH_seven_twentieths_lt])
private theorem Ut_seven_twentieths_lt_Uout : Ut (7/20:ℝ)<Uout := by
  have hσ : 0<sigma 1-sigma (7/20) :=
    sub_pos.mpr (sigma_strictMonoOn (by norm_num) (by norm_num) (by norm_num))
  have he : e*(2*(sigma 1-sigma (7/20)))<xMpos (3/8)-xMpos (7/20) :=
    (lt_div_iff₀ (mul_pos (by norm_num) hσ)).mp e_lt_guardUpper
  have hx : xMpos (7/20:ℝ)<xMpos (3/8) := xMpos_strictMonoOn (by norm_num) (by norm_num) (by norm_num)
  rw [xMpos_three_eighths] at he hx
  rw [Ut,mu_eq_pos (by norm_num : (0:ℝ)≤7/20)]
  unfold muPos b Uout
  nlinarith
private theorem mu_deriv_alpha_lower {y : ℝ} (hy : y∈Icc (1/4:ℝ) (2/5)) : alpha/2≤deriv mu y := by
  have he:=e_le_guard 2
  change e≤(1/4)*(alpha/2) at he
  rw [mu_deriv_formula ⟨by linarith [hy.1],by linarith [hy.2]⟩]
  have hq: y/sigma y≤1 := (abs_le.mp (sigma_quotient_abs_le y)).2
  have hm:=mul_le_mul_of_nonneg_left hq e_pos.le
  linarith [alpha_le hy,alpha_pos]
private theorem mu_above_central_upper {d : ℝ} (hd : d∈Icc (7/25:ℝ) Ystar) : 3-e<mu d := by
  have hneg : ContDiff ℝ ∞ (fun x : ℝ => -mu x) := mu_smooth.neg
  have hdIcc : d∈Icc (1/4:ℝ) (2/5) := ⟨by linarith [hd.1],by norm_num [Ystar] at *; linarith [hd.2]⟩
  have hderBound : ∀ x∈interior (Icc (1/4:ℝ) (2/5)),deriv (fun z : ℝ => -mu z) x≤ -(alpha/2) := by
    intro x hx
    rw [deriv.fun_neg]
    linarith [mu_deriv_alpha_lower (interior_subset hx)]
  have hh:=(convex_Icc (1/4:ℝ) (2/5)).image_sub_le_mul_sub_of_deriv_le
    hneg.continuous.continuousOn (hneg.differentiable (by simp)).differentiableOn hderBound
    (1/4) (by norm_num) d hdIcc hdIcc.1
  have hquarter : mu (1/4:ℝ)=3-e*sigma (1/4) := by
    rw [mu_eq_pos (by norm_num : (0:ℝ)≤1/4)]
    unfold muPos
    rw [xMpos_quarter]
  have hs : sigma (1/4:ℝ)-1<1/10 := by nlinarith [sigma_sq (1/4:ℝ),sigma_pos (1/4:ℝ)]
  have hm:=mul_lt_mul_of_pos_left hs e_pos
  have he:=e_le_guard 2
  change e≤(1/4)*(alpha/2) at he
  have hwidth:=mul_le_mul_of_nonneg_left (show (3/100:ℝ)≤d-1/4 by linarith [hd.1]) (show (0:ℝ)≤alpha/2 by linarith [alpha_pos])

  rw [hquarter] at hh
  nlinarith [alpha_pos]
private theorem mu_upper_at {d y : ℝ} (hd : d∈Icc (7/25:ℝ) Ystar) (hy : |y|≤d) : mu y≤mu d := by
  rw [← mu_abs y]
  by_cases hcenter : |y|≤1/4
  · exact (mu_central_upper ⟨abs_nonneg y,hcenter⟩).trans (mu_above_central_upper hd).le
  · exact mu_strictMonoOn.monotoneOn ⟨le_of_not_ge hcenter,by norm_num [Ystar] at *; linarith [hy,hd.2]⟩
      ⟨by linarith [hd.1],by norm_num [Ystar] at *; linarith [hd.2]⟩ hy
private theorem At_lt_Uout {r : ℝ} (hr : |r|≤2) : At r<Uout := by
  have hinv : |radialInverse r|<7/20 := by
    have hlo : -(7/20:ℝ)<radialInverse r := by
      apply radialClock_strictMono.lt_iff_lt.mp
      rw [radialClock_reflect,radialClock_radialInverse]
      linarith [radialClock_seven_twentieths_gt_two,(abs_le.mp hr).1]
    have hhi : radialInverse r<7/20 := by
      apply radialClock_strictMono.lt_iff_lt.mp
      rw [radialClock_radialInverse]
      linarith [radialClock_seven_twentieths_gt_two,(abs_le.mp hr).2]
    exact abs_lt.mpr ⟨hlo,hhi⟩
  rw [At_actual (hr.trans (by norm_num : (2:ℝ)≤5))]
  have hmu:=mu_upper_at (by norm_num [Ystar] : (7/20:ℝ)∈Icc (7/25) Ystar) hinv.le
  exact (sub_le_sub_right hmu b).trans_lt Ut_seven_twentieths_lt_Uout

private theorem targetCutY_gt_seven_twenty_fifths : (7/25:ℝ)<targetCutY := by
  have hs : 0<Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have he : (Real.sqrt 2)^2=2 := Real.sq_sqrt (by norm_num)
  have hh : Real.sqrt 2<2 := by nlinarith
  have hf : (1/32:ℝ)<1/(16*Real.sqrt 2) :=
    (div_lt_div_iff₀ (by norm_num) (by positivity)).mpr (by nlinarith)
  unfold targetCutY
  linarith
private theorem radialInverse_cut_bound {r : ℝ} (hr : |r|≤targetCutRadial) :
    |radialInverse r|≤targetCutY := by
  apply abs_le.mpr
  constructor
  · apply radialClock_strictMono.le_iff_le.mp
    rw [radialClock_reflect,radialClock_radialInverse]
    exact (abs_le.mp hr).1
  · apply radialClock_strictMono.le_iff_le.mp
    rw [radialClock_radialInverse]
    exact (abs_le.mp hr).2
private theorem Ut_targetCut_lt_q_five : Ut targetCutY<q 5 := by
  have hcut : targetCutY∈Icc (0:ℝ) (1/2) := ⟨by linarith [targetCutY_bounds.1],by linarith [targetCutY_bounds.2]⟩
  have hx : xMpos targetCutY<xMpos (5/16) := xMpos_strictMonoOn hcut (by norm_num) (by linarith [targetCutY_bounds.2])
  have hs : sigma (3/16:ℝ)<sigma targetCutY :=
    sigma_strictMonoOn (by norm_num) hcut.1 (by linarith [targetCutY_bounds.1])
  have he:=mul_lt_mul_of_pos_left hs e_pos
  have hxm : xMpos (5/16:ℝ)=3+c1 := by
    rw [← xTpos_complement]
    norm_num [xTpos,c1]
  rw [hxm] at hx
  rw [Ut,mu_eq_pos hcut.1,q_five_formula]
  unfold muPos b
  linarith
private theorem At_central_lt_q_five {r : ℝ} (hr : |r|≤targetCutRadial) : At r<q 5 := by
  have hrad : |r|≤5 := hr.trans (by linarith [targetCutRadial_bounds.2])
  rw [At_actual hrad]
  have hcut : targetCutY∈Icc (7/25:ℝ) Ystar :=
    ⟨targetCutY_gt_seven_twenty_fifths.le,by norm_num [Ystar] at *; linarith [targetCutY_bounds.2]⟩
  have hm:=mu_upper_at hcut (radialInverse_cut_bound hr)
  exact (sub_le_sub_right hm b).trans_lt Ut_targetCut_lt_q_five
private theorem radialClock_three_eighths_lt_three : radialClock (3/8:ℝ)<3 := by
  rw [radialClock_actual (by norm_num [radialInner] : |(3/8:ℝ)|≤radialInner),rphys]
  have hh:=physicalH_gt_complement (by norm_num [Ystar] : (3/8:ℝ)∈Ioc (1/4) Ystar)
  have hp : 0<physicalH (3/8:ℝ) := by
    linarith [(physicalH_between (by norm_num [Ystar] : |(3/8:ℝ)|≤Ystar)).1]
  exact (div_lt_iff₀ hp).mpr (by linarith)
private theorem radialClock_closed_y_abs {y : ℝ} (hy : |y|≤3/8) : |radialClock y|<3 := by
  have hb:=abs_le.mp hy
  have hlo:=radialClock_strictMono.monotone hb.1
  have hhi:=radialClock_strictMono.monotone hb.2
  rw [radialClock_reflect] at hlo
  exact abs_lt.mpr ⟨by linarith [radialClock_three_eighths_lt_three],by linarith [radialClock_three_eighths_lt_three]⟩
private theorem Rt_closed_abs {s : ℝ} (hs : s∈Icc (-10:ℝ) 10) : |Rt s|<3 := by
  rw [← radialClock_actual_M hs]
  exact radialClock_closed_y_abs (M_closed_y_bounds hs)
private theorem At_actual_M {s : ℝ} (hs : s∈Icc (-10:ℝ) 10) : At (Rt s)=Ut (M s 1) := by
  rw [At_actual (by linarith [Rt_closed_abs hs]),← radialClock_actual_M hs,radialInverse_radialClock]

private def Ubound : ℝ := (q 5+Uout)/2
private theorem Ubound_gt_q_five : q 5<Ubound := by unfold Ubound; linarith [q_five_lt_Uout]
private theorem Ubound_lt_Uout : Ubound<Uout := by unfold Ubound; linarith [q_five_lt_Uout]
private theorem Ubound_pos : 0<Ubound := q_five_pos.trans Ubound_gt_q_five
private def centralLogMargin (r : ℝ) : ℝ := Real.log (Ubound/At r)
private theorem centralLogMargin_smooth : ContDiff ℝ ∞ centralLogMargin := by
  exact (contDiff_const.div At_smooth (fun r => (by linarith [At_gt_four r] : At r≠0))).log
    (fun r => div_ne_zero Ubound_pos.ne' (by linarith [At_gt_four r]))
private theorem centralLogMargin_pos {r : ℝ} (hr : |r|≤targetCutRadial) : 0<centralLogMargin r := by
  apply Real.log_pos
  exact (lt_div_iff₀ (by linarith [At_gt_four r] : 0<At r)).mpr
    (by simpa using (At_central_lt_q_five hr).trans Ubound_gt_q_five)
private theorem centralLogMinimum_exists : ∃ c : ℝ,0<c ∧ ∀ r∈Icc (-targetCutRadial) targetCutRadial,c≤centralLogMargin r := by
  obtain ⟨r,hr,hmin⟩ := (isCompact_Icc : IsCompact (Icc (-targetCutRadial) targetCutRadial)).exists_isMinOn
    ⟨0,⟨by linarith [targetCutRadial_bounds.1],by linarith [targetCutRadial_bounds.1]⟩⟩
    centralLogMargin_smooth.continuous.continuousOn
  exact ⟨centralLogMargin r,centralLogMargin_pos (abs_le.mpr hr),hmin⟩
private def centralLogMinimum : ℝ := centralLogMinimum_exists.choose
private theorem centralLogMinimum_pos : 0<centralLogMinimum := centralLogMinimum_exists.choose_spec.1
private theorem centralLogMinimum_le {r : ℝ} (hr : |r|≤targetCutRadial) : centralLogMinimum≤centralLogMargin r :=
  centralLogMinimum_exists.choose_spec.2 r (abs_le.mp hr)
private def Cbaseline : ℝ := centralLogMinimum/(2*(1+targetCutRadial^2))
private theorem Cbaseline_pos : 0<Cbaseline := div_pos centralLogMinimum_pos (by positivity)
private theorem Cbaseline_radius_lt : Cbaseline*targetCutRadial^2<centralLogMinimum := by
  have he : Cbaseline*(2*(1+targetCutRadial^2))=centralLogMinimum := by
    unfold Cbaseline
    exact div_mul_cancel₀ _ (by positivity : (2*(1+targetCutRadial^2):ℝ)≠0)
  have hn : 0≤Cbaseline*targetCutRadial^2 := mul_nonneg Cbaseline_pos.le (sq_nonneg _)
  nlinarith [Cbaseline_pos]
private def Caxis : ℝ := Real.log (q 5/q (1/4))/(targetCutRadial^2-1)
private theorem Caxis_pos : 0<Caxis := by
  have hq : 0<q (1/4:ℝ) := by linarith [q_quarter_gt]
  have hratio : 1<q 5/q (1/4) := (lt_div_iff₀ hq).mpr (by simpa using q_strictMono (by norm_num : (1/4:ℝ)<5))
  have hden : 0<targetCutRadial^2-1 := by nlinarith [targetCutRadial_bounds.1]
  exact div_pos (Real.log_pos hratio) hden
private def Bbaseline (r : ℝ) : ℝ := At r*Real.exp (Cbaseline*(targetCutRadial^2-r^2))
private def Baxis (r : ℝ) : ℝ := At r*Real.exp (Caxis*(targetCutRadial^2-r^2))
private theorem Baxis_smooth : ContDiff ℝ ∞ Baxis := by
  exact At_smooth.mul (Real.contDiff_exp.comp (contDiff_const.mul (contDiff_const.sub (contDiff_id.pow 2))))
private theorem Baxis_reflect (r : ℝ) : Baxis (-r)=Baxis r := by simp [Baxis,At_reflect]
private theorem Baxis_axes : Baxis (-1)=q 5 ∧ Baxis 1=q 5 := by
  have hq : 0<q (1/4:ℝ) := by linarith [q_quarter_gt]
  have hden : targetCutRadial^2-1≠0 := by nlinarith [targetCutRadial_bounds.1]
  have he : Caxis*(targetCutRadial^2-1)=Real.log (q 5/q (1/4)) := div_mul_cancel₀ _ hden
  have hvalue : Baxis 1=q 5 := by
    rw [Baxis,At_axes.2]
    norm_num only [one_pow]
    rw [he,Real.exp_log (div_pos q_five_pos hq)]
    field_simp
  exact ⟨(Baxis_reflect 1).trans hvalue,hvalue⟩
private theorem Bbaseline_lt_Ubound {r : ℝ} (hr : |r|≤targetCutRadial) : Bbaseline r<Ubound := by
  have hexp : Cbaseline*(targetCutRadial^2-r^2)<centralLogMargin r := by
    have hterm:=mul_nonneg Cbaseline_pos.le (sq_nonneg r)
    linarith [Cbaseline_radius_lt,centralLogMinimum_le hr]
  have he:=Real.exp_lt_exp.mpr hexp
  rw [centralLogMargin,Real.exp_log (div_pos Ubound_pos (by linarith [At_gt_four r]))] at he
  have hm:=mul_lt_mul_of_pos_left he (by linarith [At_gt_four r] : 0<At r)
  rw [mul_div_cancel₀ _ (by linarith [At_gt_four r] : At r≠0)] at hm
  exact hm
private theorem Baxis_neighborhood_exists : ∃ ε : ℝ,0<ε ∧ ε≤1/4 ∧ ε≤(targetCutRadial-1)/4 ∧
    ∀ r : ℝ, |r-1|<ε → Baxis r<Ubound := by
  have hmem : Iio Ubound∈𝓝 (Baxis 1) := by
    rw [Baxis_axes.2]
    exact isOpen_Iio.mem_nhds Ubound_gt_q_five
  have hcontinuous : ContinuousAt Baxis (1:ℝ) := Baxis_smooth.continuous.continuousAt
  have hevent : ∀ᶠ r in 𝓝 (1:ℝ),Baxis r<Ubound := by
    filter_upwards [hcontinuous.preimage_mem_nhds hmem] with r hr
    change Baxis r<Ubound at hr
    exact hr
  obtain ⟨δ,hδ,hδbound⟩ := Metric.eventually_nhds_iff.mp hevent
  let ε:=min (δ/2) (min (1/4:ℝ) ((targetCutRadial-1)/4))
  have hε : 0<ε := lt_min (by positivity) (lt_min (by norm_num) (div_pos (by linarith [targetCutRadial_bounds.1]) (by norm_num)))
  refine ⟨ε,hε,(min_le_right _ _).trans (min_le_left _ _),(min_le_right _ _).trans (min_le_right _ _),?_⟩
  intro r hr
  apply hδbound
  have hlt : |r-1|<δ := hr.trans (lt_of_le_of_lt (min_le_left _ _) (by linarith))
  simpa only [Real.dist_eq,abs_sub_comm] using hlt

private def axisRadius : ℝ := Baxis_neighborhood_exists.choose
private theorem axisRadius_pos : 0<axisRadius := Baxis_neighborhood_exists.choose_spec.1
private theorem axisRadius_quarter : axisRadius≤1/4 := Baxis_neighborhood_exists.choose_spec.2.1
private theorem axisRadius_cut_gap : axisRadius≤(targetCutRadial-1)/4 := Baxis_neighborhood_exists.choose_spec.2.2.1
private theorem Baxis_near_axis {r : ℝ} (hr : |r-1|<axisRadius) : Baxis r<Ubound :=
  Baxis_neighborhood_exists.choose_spec.2.2.2 r hr
private def axisPulse (r : ℝ) : ℝ := tau ((axisRadius^2-(r-1)^2)/((3/4)*axisRadius^2))
private def axisWeight (r : ℝ) : ℝ := axisPulse r+axisPulse (-r)
private theorem axisPulse_smooth : ContDiff ℝ ∞ axisPulse := by unfold axisPulse tau; fun_prop
private theorem axisPulse_nonneg (r : ℝ) : 0≤axisPulse r := Real.smoothTransition.nonneg _
private theorem axisPulse_le_one (r : ℝ) : axisPulse r≤1 := Real.smoothTransition.le_one _
private theorem axisPulse_zero {r : ℝ} (hr : axisRadius≤|r-1|) : axisPulse r=0 := by
  apply tau_zero_of_nonpos
  have hsq : axisRadius^2≤(r-1)^2 := by nlinarith [sq_abs (r-1),abs_nonneg (r-1),axisRadius_pos]
  exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
private theorem axisPulse_support {r : ℝ} (hr : axisPulse r≠0) : |r-1|<axisRadius := by
  by_contra h
  exact hr (axisPulse_zero (le_of_not_gt h))
private theorem axisPulse_center : axisPulse 1=1 := by
  have hsq : 0<axisRadius^2 := sq_pos_of_pos axisRadius_pos
  apply tau_one_of_one_le
  exact (le_div_iff₀ (mul_pos (by norm_num) hsq)).mpr (by nlinarith)
private theorem axisPulse_disjoint {r : ℝ} (hr : axisPulse r≠0) : axisPulse (-r)=0 := by
  have hb:=abs_lt.mp (axisPulse_support hr)
  apply axisPulse_zero
  have hdist : axisRadius≤r+1 := by linarith [axisRadius_quarter,hb.1]
  have he : -r-1= -(r+1) := by ring
  rw [he,abs_neg]
  exact hdist.trans (le_abs_self _)
private theorem axisPulse_neg_center : axisPulse (-1)=0 :=
  axisPulse_zero (by norm_num; linarith [axisRadius_quarter])
private theorem axisWeight_smooth : ContDiff ℝ ∞ axisWeight := axisPulse_smooth.add (axisPulse_smooth.comp contDiff_id.neg)
private theorem axisWeight_bounds (r : ℝ) : 0≤axisWeight r ∧ axisWeight r≤1 := by
  constructor
  · exact add_nonneg (axisPulse_nonneg r) (axisPulse_nonneg (-r))
  · by_cases hp : axisPulse r=0
    · simpa [axisWeight,hp] using axisPulse_le_one (-r)
    · simpa [axisWeight,axisPulse_disjoint hp] using axisPulse_le_one r
private theorem axisWeight_reflect (r : ℝ) : axisWeight (-r)=axisWeight r := by simp [axisWeight,add_comm]
private theorem axisWeight_axes : axisWeight (-1)=1 ∧ axisWeight 1=1 := by simp [axisWeight,axisPulse_center,axisPulse_neg_center]
private theorem Baxis_axisWeight_support {r : ℝ} (hr : axisWeight r≠0) : Baxis r<Ubound := by
  by_cases hp : axisPulse r=0
  · have hm : axisPulse (-r)≠0 := by intro h; exact hr (by simp [axisWeight,hp,h])
    have h:=Baxis_near_axis (axisPulse_support hm)
    rwa [Baxis_reflect] at h
  · exact Baxis_near_axis (axisPulse_support hp)
private def C (r : ℝ) : ℝ := (1-axisWeight r)*Cbaseline+axisWeight r*Caxis
private theorem C_smooth : ContDiff ℝ ∞ C :=
  ((contDiff_const.sub axisWeight_smooth).mul contDiff_const).add (axisWeight_smooth.mul contDiff_const)
private theorem C_reflect (r : ℝ) : C (-r)=C r := by rw [C,axisWeight_reflect]; rfl
private theorem C_pos (r : ℝ) : 0<C r := by
  have hb:=axisWeight_bounds r
  by_cases hz : axisWeight r=0
  · simpa [C,hz] using Cbaseline_pos
  · have hp:=mul_pos (lt_of_le_of_ne hb.1 (Ne.symm hz)) Caxis_pos
    have hn:=mul_nonneg (sub_nonneg.mpr hb.2) Cbaseline_pos.le
    unfold C
    linarith
private theorem C_axes : C (-1)=Caxis ∧ C 1=Caxis := by simp [C,axisWeight_axes]
private def Bstar (r : ℝ) : ℝ := At r*Real.exp (C r*(targetCutRadial^2-r^2))
private theorem Bstar_smooth : ContDiff ℝ ∞ Bstar :=
  At_smooth.mul ((C_smooth.mul (contDiff_const.sub (contDiff_id.pow 2))).exp)
private theorem Bstar_pos (r : ℝ) : 0<Bstar r := mul_pos (by linarith [At_gt_four r]) (Real.exp_pos _)
private theorem Bstar_reflect (r : ℝ) : Bstar (-r)=Bstar r := by simp [Bstar,At_reflect,C_reflect]
private theorem Bstar_axes : Bstar (-1)=q 5 ∧ Bstar 1=q 5 := by
  constructor
  · have h : Bstar (-1)=Baxis (-1) := by rw [Bstar,C_axes.1]; rfl
    exact h.trans Baxis_axes.1
  · have h : Bstar 1=Baxis 1 := by rw [Bstar,C_axes.2]; rfl
    exact h.trans Baxis_axes.2
private theorem Bstar_inside {r : ℝ} (hr : |r|<targetCutRadial) : At r<Bstar r := by
  have hsq : r^2<targetCutRadial^2 := by nlinarith [sq_abs r,abs_nonneg r,targetCutRadial_bounds.1]
  have he : 1<Real.exp (C r*(targetCutRadial^2-r^2)) := Real.one_lt_exp_iff.mpr (mul_pos (C_pos r) (sub_pos.mpr hsq))
  simpa [Bstar] using mul_lt_mul_of_pos_left he (by linarith [At_gt_four r] : 0<At r)
private theorem Bstar_outside {r : ℝ} (hr : targetCutRadial < |r|) : Bstar r<At r := by
  have hsq : targetCutRadial^2<r^2 := by nlinarith [sq_abs r,abs_nonneg r,targetCutRadial_bounds.1]
  have he : Real.exp (C r*(targetCutRadial^2-r^2))<1 := Real.exp_lt_one_iff.mpr (mul_neg_of_pos_of_neg (C_pos r) (sub_neg.mpr hsq))
  simpa [Bstar] using mul_lt_mul_of_pos_left he (by linarith [At_gt_four r] : 0<At r)
private theorem Bstar_cut : Bstar (-targetCutRadial)=At (-targetCutRadial) ∧ Bstar targetCutRadial=At targetCutRadial := by simp [Bstar]
private theorem Bstar_log_difference (r : ℝ) : Real.log (Bstar r)-Real.log (At r)=C r*(targetCutRadial^2-r^2) := by
  rw [Bstar,Real.log_mul (by linarith [At_gt_four r] : At r≠0) (Real.exp_ne_zero _),Real.log_exp]
  ring
private theorem Bstar_central_bound {r : ℝ} (hr : |r|≤targetCutRadial) : Bstar r<Ubound := by
  by_cases hz : axisWeight r=0
  · simpa [Bstar,C,hz,Bbaseline] using Bbaseline_lt_Ubound hr
  have haxis:=Baxis_axisWeight_support hz
  have hat : 0<At r := by linarith [At_gt_four r]
  let δ:=targetCutRadial^2-r^2
  let L:=Real.log (Ubound/At r)
  have heL : Real.exp L=Ubound/At r := Real.exp_log (div_pos Ubound_pos hat)
  have hb : Cbaseline*δ<L := by
    have h:=Bbaseline_lt_Ubound hr
    apply Real.exp_lt_exp.mp
    rw [heL]
    exact (lt_div_iff₀ hat).mpr (by simpa [Bbaseline,δ,mul_comm] using h)
  have ha : Caxis*δ<L := by
    apply Real.exp_lt_exp.mp
    rw [heL]
    exact (lt_div_iff₀ hat).mpr (by simpa [Baxis,δ,mul_comm] using haxis)
  have hw:=axisWeight_bounds r
  have hp:=mul_pos (lt_of_le_of_ne hw.1 (Ne.symm hz)) (sub_pos.mpr ha)
  have hn:=mul_nonneg (sub_nonneg.mpr hw.2) (sub_pos.mpr hb).le
  have hc : C r*δ<L := by unfold C; nlinarith
  have he:=Real.exp_lt_exp.mpr hc
  rw [heL] at he
  have hm:=mul_lt_mul_of_pos_left he hat
  rw [mul_div_cancel₀ _ hat.ne'] at hm
  exact hm

private def modelRadiusSource (s : ℝ) : ℝ := modelCutoff s*Um s+(1-modelCutoff s)
private theorem modelRadiusSource_smooth : ContDiff ℝ ∞ modelRadiusSource :=
  (modelCutoff_smooth.mul Um_smooth).add (contDiff_const.sub modelCutoff_smooth)
private theorem modelRadiusSource_pos (s : ℝ) : 0<modelRadiusSource s := by
  have h0:=modelCutoff_nonneg s
  have h1:=modelCutoff_le_one s
  by_cases hz : modelCutoff s=0
  · simp [modelRadiusSource,hz]
  have hinside : |s|<modelOuter := by
    by_contra h
    exact hz (modelCutoff_zero (le_of_not_gt h))
  have hs : s∈Icc (-11:ℝ) 11 := by
    have hb:=abs_lt.mp hinside
    norm_num [modelOuter] at hb
    constructor <;> linarith [hb.1,hb.2]
  have hm:=mul_pos (lt_of_le_of_ne h0 (Ne.symm hz)) (Um_pos hs)
  unfold modelRadiusSource
  linarith
private def modelRadius (r : ℝ) : ℝ := modelRadiusSource (modelInverse r)
private theorem modelRadius_smooth : ContDiff ℝ ∞ modelRadius := modelRadiusSource_smooth.comp modelInverse_smooth
private theorem modelRadius_pos (r : ℝ) : 0<modelRadius r := modelRadiusSource_pos _
private theorem modelRadius_actual {s : ℝ} (hs : |s|≤modelInner) : modelRadius (Rm s)=Um s := by
  rw [modelRadius,← modelClock_actual hs,modelInverse_modelClock]
  simp [modelRadiusSource,modelCutoff_one hs]
private def modelLogGap (r : ℝ) : ℝ := Real.log (Uc r)-Real.log (modelRadius r)
private theorem modelLogGap_smooth : ContDiff ℝ ∞ modelLogGap :=
  (Uc_smooth.log (fun r => (Uc_pos r).ne')).sub (modelRadius_smooth.log (fun r => (modelRadius_pos r).ne'))
private theorem modelLogGap_actual {s : ℝ} (hs : |s|≤modelInner) :
    modelLogGap (Rm s)=Real.log (Uc (Rm s))-Real.log (Um s) := by rw [modelLogGap,modelRadius_actual hs]

private def radialCircleAngularSlope (u r : ℝ) : ℝ :=
  2*qInverse (u*((1+r)/2))*(qDensity (qInverse (u*((1+r)/2))))⁻¹*(u/2)+
  2*qInverse (u*((1-r)/2))*(qDensity (qInverse (u*((1-r)/2))))⁻¹*(-u/2)
private theorem radialCircle_path_hasDerivAt {u r : ℝ→ℝ} {t u' r' : ℝ}
    (hu : HasDerivAt u u' t) (hr : HasDerivAt r r' t) :
    HasDerivAt (fun s => radialCircle (u s) (r s))
      (radialCircleSlope (u t) (r t)*u'+radialCircleAngularSlope (u t) (r t)*r') t := by
  have hplus:=hu.fun_mul (((hasDerivAt_const t (1:ℝ)).fun_add hr).div_const 2)
  have hminus:=hu.fun_mul (((hasDerivAt_const t (1:ℝ)).fun_sub hr).div_const 2)
  have ha:=(qInverse_hasDerivAt (u t*((1+r t)/2))).comp t hplus
  have hb:=(qInverse_hasDerivAt (u t*((1-r t)/2))).comp t hminus
  convert (ha.pow 2).fun_add (hb.pow 2) using 1
  · funext s
    rfl
  · norm_num [radialCircleSlope,radialCircleAngularSlope]
    ring
private theorem Uc_deriv_relation (r : ℝ) :
    radialCircleSlope (Uc r) r*deriv Uc r+radialCircleAngularSlope (Uc r) r=0 := by
  have hu:=(Uc_smooth.differentiable (by simp) r).hasDerivAt
  have hpath:=radialCircle_path_hasDerivAt hu (hasDerivAt_id r)
  simp only [id_eq,mul_one] at hpath
  have he : (fun s : ℝ => radialCircle (Uc s) s)=(fun _ : ℝ => (25:ℝ)) := by funext s; exact Uc_spec s
  rw [he] at hpath
  have h:=hpath.unique (hasDerivAt_const r (25:ℝ))
  simpa only [mul_one] using h
private def modelCutSource (i : Fin 2) : ℝ := ![-modelCutClock,modelCutClock] i
private theorem modelCutSource_abs (i : Fin 2) : |modelCutSource i|=modelCutClock := by
  have hc : 0<modelCutClock := by linarith [modelCutClock_bounds.1]
  fin_cases i <;> simp [modelCutSource,abs_of_pos hc]
private theorem modelCutSource_closed (i : Fin 2) : modelCutSource i∈Icc (-11:ℝ) 11 := by
  have h:=modelCutSource_abs i
  have hb:=modelCutClock_bounds
  apply abs_le.mp
  linarith
private theorem radialCircle_cut_source_deriv (i : Fin 2) :
    radialCircleSlope (Um (modelCutSource i)) (Rm (modelCutSource i))*deriv Um (modelCutSource i)+
      radialCircleAngularSlope (Um (modelCutSource i)) (Rm (modelCutSource i))*deriv Rm (modelCutSource i)=
      4*modelCutSource i := by
  let s:=modelCutSource i
  have hu:=(Um_smooth.differentiable (by simp) s).hasDerivAt
  have hr : HasDerivAt Rm (deriv Rm s) s := by
    rw [(Rm_hasDerivAt (modelCutSource_closed i)).deriv]
    exact Rm_hasDerivAt (modelCutSource_closed i)
  have hpath:=radialCircle_path_hasDerivAt hu hr
  have hU : IsOpen {z : ℝ | 2 < |z| ∧ |z|<4} :=
    (isOpen_lt continuous_const continuous_abs).inter (isOpen_lt continuous_abs continuous_const)
  have hsU : s∈{z : ℝ | 2 < |z| ∧ |z|<4} := by
    dsimp [s]
    rw [modelCutSource_abs]
    exact modelCutClock_bounds
  have he : (fun z : ℝ => radialCircle (Um z) (Rm z)) =ᶠ[𝓝 s] (fun z => 2*z^2) := by
    filter_upwards [hU.mem_nhds hsU] with z hz
    have hb:=abs_lt.mp hz.2
    rw [radialCircle_explicitDiagonal ⟨by linarith [hb.1],by linarith [hb.2]⟩,
      explicitDiagonal_norm_outer (by linarith [hz.1])]
  have hright : HasDerivAt (fun z : ℝ => 2*z^2) (4*s) s := by
    convert ((hasDerivAt_id s).pow 2).const_mul (2:ℝ) using 1 <;> norm_num
    ring
  exact (hpath.congr_of_eventuallyEq he.symm).unique hright

private def modelCutRadial : ℝ := Rm modelCutClock
private theorem modelCutRadial_gt_one : 1<modelCutRadial := by
  have hc:=modelCutClock_closed.1
  have h:=Rm_strictMonoOn (by norm_num : (1/4:ℝ)∈Icc (-11) 11)
    ⟨by linarith [hc.1],by linarith [hc.2]⟩ (by linarith [modelCutClock_bounds.1])
  rwa [Rm_quarter] at h
private theorem Um_modelCut_reflect : Um (-modelCutClock)=Um modelCutClock := by
  have hpos : 3/2≤|modelCutClock| := by rw [abs_of_pos (by linarith [modelCutClock_bounds.1])]; linarith [modelCutClock_bounds.1]
  have hneg : 3/2≤|-modelCutClock| := by simpa only [abs_neg] using hpos
  rw [Um,Um,explicitTheta_tails hneg,explicitTheta_tails hpos,neg_neg]
  ring
private theorem Rm_modelCut_reflect : Rm (-modelCutClock)= -modelCutRadial := by
  have hpos : 3/2≤|modelCutClock| := by rw [abs_of_pos (by linarith [modelCutClock_bounds.1])]; linarith [modelCutClock_bounds.1]
  have hneg : 3/2≤|-modelCutClock| := by simpa only [abs_neg] using hpos
  unfold modelCutRadial Rm
  rw [explicitTheta_tails hneg,explicitTheta_tails hpos,neg_neg,Um_modelCut_reflect]
  ring
private theorem angularClock_cut_radials : angularClock (-modelCutRadial)= -targetCutRadial ∧
    angularClock modelCutRadial=targetCutRadial := by
  constructor
  · simpa only [Rm_modelCut_reflect] using angularClock_two_cuts.2
  · exact angularClock_two_cuts.1
private def movingCutRadial (t : ℝ) : ℝ := (1-tau t)*modelCutRadial+tau t*targetCutRadial
private theorem movingCutRadial_gt_one (t : ℝ) : 1<movingCutRadial t := by
  have h0:=Real.smoothTransition.nonneg t
  have h1:=Real.smoothTransition.le_one t
  by_cases hz : tau t=0
  · simpa [movingCutRadial,hz] using modelCutRadial_gt_one
  have hp:=mul_pos (lt_of_le_of_ne h0 (Ne.symm hz)) (sub_pos.mpr targetCutRadial_bounds.1)
  have hn:=mul_nonneg (sub_nonneg.mpr h1) (sub_pos.mpr modelCutRadial_gt_one).le
  unfold movingCutRadial
  nlinarith
private theorem angularTime_cut_radials (t : ℝ) :
    angularTime t (-modelCutRadial)= -movingCutRadial t ∧
    angularTime t modelCutRadial=movingCutRadial t := by
  constructor
  · rw [angularTime,angularClock_cut_radials.1]
    unfold movingCutRadial
    ring
  · rw [angularTime,angularClock_cut_radials.2]
    rfl
private theorem modelLogGap_cut : modelLogGap (-modelCutRadial)=0 ∧ modelLogGap modelCutRadial=0 := by
  have hpc : |modelCutClock|≤modelInner := by
    rw [abs_of_pos (by linarith [modelCutClock_bounds.1])]
    norm_num [modelInner]
    linarith [modelCutClock_bounds.2]
  have hnc : |-modelCutClock|≤modelInner := by simpa only [abs_neg] using hpc
  constructor
  · rw [← Rm_modelCut_reflect,modelLogGap_actual hnc,Uc_modelCuts.2,sub_self]
  · change modelLogGap (Rm modelCutClock)=0
    rw [modelLogGap_actual hpc,Uc_modelCuts.1,sub_self]

private theorem Rm_padded_abs_lt_two {s : ℝ} (hs : s∈Icc (-11:ℝ) 11) : |Rm s|<2 := by
  have hU:=Um_pos hs
  have hnum : -2*Um s<q s-q (explicitTheta s) ∧ q s-q (explicitTheta s)<2*Um s := by
    by_cases hn : s<0
    · have hab:=abs_le.mp (q_negative_uniform (s:=s) ⟨hs.1,hn.le⟩)
      have ht:=explicitTheta_negative_range (s:=s) ⟨hs.1,hn.le⟩
      have hp:=q_positive_value_lower ht.1
      unfold Um
      constructor <;> nlinarith [hab.1,hab.2]
    by_cases hp : 1/4<s
    · have ht:=explicitTheta_positive_range (s:=s) ⟨hp.le,hs.2⟩
      have hab:=abs_le.mp (q_negative_uniform ht)
      have hq:=q_positive_value_lower hp.le
      unfold Um
      constructor <;> nlinarith [hab.1,hab.2]
    have hc : s∈Icc (0:ℝ) (1/4) := ⟨le_of_not_gt hn,le_of_not_gt hp⟩
    have ht:=explicitTheta_central (s:=s) (abs_le.mpr ⟨by linarith [hc.1],by linarith [hc.2]⟩)
    have hA : 0≤q s := by have h:=q_strictMono.monotone hc.1; simpa only [q_zero] using h
    have hD : 0≤q (explicitTheta s) := by
      have h:=q_strictMono.monotone (show 0≤explicitTheta s by rw [ht]; linarith [hc.2])
      simpa only [q_zero] using h
    change 0<q s+q (explicitTheta s) at hU
    unfold Um
    constructor <;> linarith
  apply abs_lt.mpr
  constructor
  · exact (lt_div_iff₀ hU).mpr hnum.1
  · exact (div_lt_iff₀ hU).mpr hnum.2
private theorem angularClock_actual_padded {s : ℝ} (hs : |s|≤modelInner) :
    angularClock (Rm s)=targetRadialClock s := by
  have hs11 : s∈Icc (-11:ℝ) 11 := by
    have hb:=abs_le.mp hs
    norm_num [modelInner] at hb
    constructor <;> linarith [hb.1,hb.2]
  have hr:=abs_lt.mp (Rm_padded_abs_lt_two hs11)
  have hwin : Rm s∈Icc angularLeftInner angularRightInner :=
    ⟨by linarith [angular_window.2.1,hr.1],by linarith [angular_window.2.2.1,hr.2]⟩
  rw [angularClock_actual hwin,localAngular,← modelClock_actual hs,modelInverse_modelClock]
private theorem targetSourceClock_strictMono : StrictMono targetSourceClock :=
  strictMono_of_hasDerivAt_pos targetSourceClock_hasDerivAt (fun s => mul_pos (by norm_num) (density_pos 1 s))
private theorem targetSourceClock_inner_endpoints :
    targetSourceClock (-modelInner)= -radialInner ∧ targetSourceClock modelInner=radialInner := by
  constructor
  · unfold targetSourceClock fM
    rw [clock_left 1 (by norm_num [modelInner] : -modelInner≤0)]
    norm_num [modelInner,radialInner,clockOffset,clockEpsilon]
  · unfold targetSourceClock fM
    rw [clock_right 1 (by norm_num [modelInner] : (2:ℝ)≤modelInner)]
    norm_num [modelInner,radialInner,clockOffset,clockEpsilon,densityCoefficient]
private theorem targetSourceClock_inner_bound {s : ℝ} (hs : |s|≤modelInner) : |targetSourceClock s|≤radialInner := by
  have hb:=abs_le.mp hs
  have hlo:=targetSourceClock_strictMono.monotone hb.1
  have hhi:=targetSourceClock_strictMono.monotone hb.2
  rw [targetSourceClock_inner_endpoints.1] at hlo
  rw [targetSourceClock_inner_endpoints.2] at hhi
  exact abs_le.mpr ⟨hlo,hhi⟩
private theorem targetRadialClock_inner_actual {s : ℝ} (hs : |s|≤modelInner) : targetRadialClock s=Rt s := by
  have hs11 : s∈Icc (-11:ℝ) 11 := by
    have hb:=abs_le.mp hs
    norm_num [modelInner] at hb
    constructor <;> linarith [hb.1,hb.2]
  have hy : M s 1=targetSourceClock s := by rw [M_padded_coordinates hs11]; rfl
  rw [targetRadialClock,radialClock_actual (targetSourceClock_inner_bound hs)]
  rw [Rt_actual_physical hs11,hy]
private theorem angularClock_actual_inner {s : ℝ} (hs : |s|≤modelInner) : angularClock (Rm s)=Rt s :=
  (angularClock_actual_padded hs).trans (targetRadialClock_inner_actual hs)
private theorem radialClock_inner_lt_four : radialClock radialInner<4 := by
  rw [radialClock_actual (by norm_num [radialInner] : |radialInner|≤radialInner),rphys]
  have hhi : radialInner∈Ioc (1/4:ℝ) Ystar := by norm_num [radialInner,Ystar]
  have hh:=physicalH_gt_complement hhi
  have hp : 0<physicalH radialInner := by linarith [(physicalH_between (by norm_num [radialInner,Ystar] : |radialInner|≤Ystar)).1]
  exact (div_lt_iff₀ hp).mpr (by norm_num [radialInner] at *; linarith)
private theorem targetRadialClock_inner_abs {s : ℝ} (hs : |s|≤modelInner) : |targetRadialClock s|<4 := by
  have hb:=abs_le.mp (targetSourceClock_inner_bound hs)
  have hlo:=radialClock_strictMono.monotone hb.1
  have hhi:=radialClock_strictMono.monotone hb.2
  rw [radialClock_reflect] at hlo
  change |radialClock (targetSourceClock s)|<4
  exact abs_lt.mpr ⟨by linarith [radialClock_inner_lt_four],by linarith [radialClock_inner_lt_four]⟩

private theorem exp_weighted_log_lt {a b U w : ℝ} (ha : 0<a) (hb : 0<b) (hU : 0<U)
    (hA : a<U) (hB : b<U) (hw : 0≤w ∧ w≤1) :
    Real.exp ((1-w)*Real.log a+w*Real.log b)<U := by
  have hlA:=Real.log_lt_log ha hA
  have hlB:=Real.log_lt_log hb hB
  rw [← Real.exp_log hU]
  apply Real.exp_lt_exp.mpr
  by_cases hz : w=0
  · simpa [hz] using hlA
  have hp:=mul_pos (lt_of_le_of_ne hw.1 (Ne.symm hz)) (sub_pos.mpr hlB)
  have hn:=mul_nonneg (sub_nonneg.mpr hw.2) (sub_pos.mpr hlA).le
  nlinarith
private def tinyRadius : ℝ := -q (-5)
private theorem tinyRadius_pos : 0<tinyRadius := by
  have h:=q_strictMono (by norm_num : (-5:ℝ)<0)
  rw [q_zero] at h
  exact neg_pos.mpr h
private theorem tinyRadius_bound : tinyRadius≤129/2048 := by
  have h:=q_negative_value_bound (by norm_num : (-5:ℝ)∈Icc (-11) 0)
  have hn : q (-5)<0 := by have h:=q_strictMono (by norm_num : (-5:ℝ)<0); simpa only [q_zero] using h
  rw [abs_of_neg hn] at h
  norm_num [cneg] at h
  exact h
private def Btiny (r : ℝ) : ℝ := tinyRadius/sigma r
private theorem Btiny_smooth : ContDiff ℝ ∞ Btiny := contDiff_const.div sigma_smooth (fun r => (sigma_pos r).ne')
private theorem Btiny_pos (r : ℝ) : 0<Btiny r := div_pos tinyRadius_pos (sigma_pos r)
private theorem Btiny_le (r : ℝ) : Btiny r≤tinyRadius := by
  apply (div_le_iff₀ (sigma_pos r)).mpr
  have h:=mul_le_mul_of_nonneg_left (sigma_ge_one r) tinyRadius_pos.le
  simpa only [mul_one] using h
private theorem Btiny_reflect (r : ℝ) : Btiny (-r)=Btiny r := by rw [Btiny,sigma_reflect]; rfl
private theorem Btiny_lt_At (r : ℝ) : Btiny r<At r := by linarith [Btiny_le r,tinyRadius_bound,At_gt_four r]
private theorem Btiny_lt_Uout (r : ℝ) : Btiny r<Uout := by
  linarith [Btiny_le r,tinyRadius_bound,q_five_gt_twenty_three_quarters,q_five_lt_Uout]
private theorem Bstar_lt_Uout {r : ℝ} (hr : |r|≤2) : Bstar r<Uout := by
  by_cases hc : |r|≤targetCutRadial
  · exact (Bstar_central_bound hc).trans Ubound_lt_Uout
  · exact (Bstar_outside (lt_of_not_ge hc)).trans (At_lt_Uout hr)
private def boundaryDelta : ℝ := (2-targetCutRadial)/4
private def boundaryInner : ℝ := targetCutRadial+boundaryDelta
private def boundaryOuter : ℝ := targetCutRadial+2*boundaryDelta
private theorem boundary_radii : 1<targetCutRadial ∧ targetCutRadial<boundaryInner ∧
    boundaryInner<boundaryOuter ∧ boundaryOuter<2 := by
  have h:=targetCutRadial_bounds
  unfold boundaryInner boundaryOuter boundaryDelta
  refine ⟨h.1,?_,?_,?_⟩ <;> linarith [h.2]
private def boundaryCutoff (r : ℝ) : ℝ := tau ((boundaryOuter^2-r^2)/(boundaryOuter^2-boundaryInner^2))
private theorem boundaryCutoff_smooth : ContDiff ℝ ∞ boundaryCutoff := by unfold boundaryCutoff tau; fun_prop
private theorem boundaryCutoff_bounds (r : ℝ) : 0≤boundaryCutoff r ∧ boundaryCutoff r≤1 :=
  ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩
private theorem boundaryCutoff_den_pos : 0<boundaryOuter^2-boundaryInner^2 := by
  nlinarith [boundary_radii.1,boundary_radii.2.1,boundary_radii.2.2.1]
private theorem boundaryCutoff_one {r : ℝ} (hr : |r|≤boundaryInner) : boundaryCutoff r=1 := by
  apply tau_one_of_one_le
  have hs : r^2≤boundaryInner^2 := by nlinarith [sq_abs r,abs_nonneg r,boundary_radii.1,boundary_radii.2.1]
  exact (le_div_iff₀ boundaryCutoff_den_pos).mpr (by linarith)
private theorem boundaryCutoff_zero {r : ℝ} (hr : boundaryOuter≤|r|) : boundaryCutoff r=0 := by
  apply tau_zero_of_nonpos
  have hs : boundaryOuter^2≤r^2 := by nlinarith [sq_abs r,abs_nonneg r,boundary_radii.1,boundary_radii.2.1,boundary_radii.2.2.1]
  exact div_nonpos_of_nonpos_of_nonneg (by linarith) boundaryCutoff_den_pos.le
private def Bmiddle (r : ℝ) : ℝ := Real.exp (boundaryCutoff r*Real.log (Bstar r)+(1-boundaryCutoff r)*Real.log (Btiny r))
private theorem Bmiddle_smooth : ContDiff ℝ ∞ Bmiddle :=
  ((boundaryCutoff_smooth.mul (Bstar_smooth.log (fun r => (Bstar_pos r).ne'))).add
    ((contDiff_const.sub boundaryCutoff_smooth).mul (Btiny_smooth.log (fun r => (Btiny_pos r).ne')))).exp
private theorem Bmiddle_pos (r : ℝ) : 0<Bmiddle r := Real.exp_pos _
private theorem Bmiddle_star {r : ℝ} (hr : |r|≤boundaryInner) : Bmiddle r=Bstar r := by
  rw [Bmiddle,boundaryCutoff_one hr]
  simpa using Real.exp_log (Bstar_pos r)
private theorem Bmiddle_tiny {r : ℝ} (hr : boundaryOuter≤|r|) : Bmiddle r=Btiny r := by
  rw [Bmiddle,boundaryCutoff_zero hr]
  simpa using Real.exp_log (Btiny_pos r)
private theorem Bmiddle_lt_Uout {r : ℝ} (hr : |r|≤2) : Bmiddle r<Uout := by
  have hU : 0<Uout := q_five_pos.trans q_five_lt_Uout
  simpa only [Bmiddle,add_comm] using exp_weighted_log_lt (Btiny_pos r) (Bstar_pos r) hU
    (Btiny_lt_Uout r) (Bstar_lt_Uout hr) (boundaryCutoff_bounds r)
private theorem Bmiddle_outside {r : ℝ} (hr : targetCutRadial < |r|) : Bmiddle r<At r := by
  simpa only [Bmiddle,add_comm] using exp_weighted_log_lt (Btiny_pos r) (Bstar_pos r)
    (by linarith [At_gt_four r] : 0<At r) (Btiny_lt_At r) (Bstar_outside hr) (boundaryCutoff_bounds r)
private def farBoundaryCutoff (r : ℝ) : ℝ := tau ((25-r^2)/9)
private theorem farBoundaryCutoff_smooth : ContDiff ℝ ∞ farBoundaryCutoff := by unfold farBoundaryCutoff tau; fun_prop
private theorem farBoundaryCutoff_one {r : ℝ} (hr : |r|≤4) : farBoundaryCutoff r=1 := by
  apply tau_one_of_one_le
  have hs : r^2≤16 := by nlinarith [sq_abs r,abs_nonneg r]
  exact (le_div_iff₀ (by norm_num : (0:ℝ)<9)).mpr (by linarith)
private theorem farBoundaryCutoff_zero {r : ℝ} (hr : 5≤|r|) : farBoundaryCutoff r=0 := by
  apply tau_zero_of_nonpos
  have hs : 25≤r^2 := by nlinarith [sq_abs r,abs_nonneg r]
  exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by norm_num)
private def B (r : ℝ) : ℝ := Real.exp (farBoundaryCutoff r*Real.log (Bmiddle r)+(1-farBoundaryCutoff r)*Real.log (Uc r))
private theorem B_smooth : ContDiff ℝ ∞ B :=
  ((farBoundaryCutoff_smooth.mul (Bmiddle_smooth.log (fun r => (Bmiddle_pos r).ne'))).add
    ((contDiff_const.sub farBoundaryCutoff_smooth).mul (Uc_smooth.log (fun r => (Uc_pos r).ne')))).exp
private theorem B_pos (r : ℝ) : 0<B r := Real.exp_pos _
private theorem B_middle {r : ℝ} (hr : |r|≤4) : B r=Bmiddle r := by
  rw [B,farBoundaryCutoff_one hr]
  simpa using Real.exp_log (Bmiddle_pos r)
private theorem B_circle_tail {r : ℝ} (hr : 5≤|r|) : B r=Uc r := by
  rw [B,farBoundaryCutoff_zero hr]
  simpa using Real.exp_log (Uc_pos r)
private theorem B_star {r : ℝ} (hr : |r|≤boundaryInner) : B r=Bstar r := by
  have h4 : |r|≤4 := hr.trans (by linarith [boundary_radii.2.2.1,boundary_radii.2.2.2])
  rw [B_middle h4,Bmiddle_star hr]
private theorem B_axes : B (-1)=q 5 ∧ B 1=q 5 := by
  constructor
  · rw [B_star (by norm_num; linarith [boundary_radii.1,boundary_radii.2.1]),Bstar_axes.1]
  · rw [B_star (by norm_num; linarith [boundary_radii.1,boundary_radii.2.1]),Bstar_axes.2]
private theorem B_cuts : B (-targetCutRadial)=At (-targetCutRadial) ∧ B targetCutRadial=At targetCutRadial := by
  have hp : |targetCutRadial|≤boundaryInner := by rw [abs_of_pos (by linarith [boundary_radii.1])]; exact boundary_radii.2.1.le
  constructor
  · rw [B_star (by simpa only [abs_neg] using hp),Bstar_cut.1]
  · rw [B_star hp,Bstar_cut.2]
private theorem B_lt_Uout {r : ℝ} (hr : |r|≤2) : B r<Uout :=
  (B_middle (hr.trans (by norm_num))).trans_lt (Bmiddle_lt_Uout hr)
private theorem B_inside {r : ℝ} (hr : |r|<targetCutRadial) : At r<B r := by
  rw [B_star (hr.le.trans boundary_radii.2.1.le)]
  exact Bstar_inside hr
private theorem B_outside_middle {r : ℝ} (hr : targetCutRadial < |r|) (hr4 : |r|≤4) : B r<At r := by
  rw [B_middle hr4]
  exact Bmiddle_outside hr

private theorem modelCutSource_inner (i : Fin 2) : |modelCutSource i|<modelInner := by
  rw [modelCutSource_abs]
  norm_num [modelInner]
  linarith [modelCutClock_bounds.2]
private theorem Uc_modelCutSource (i : Fin 2) :
    Uc (Rm (modelCutSource i))=Um (modelCutSource i) := by
  fin_cases i
  · exact Uc_modelCuts.2
  · exact Uc_modelCuts.1
private theorem modelLogGap_comp_deriv_at_cut (i : Fin 2) :
    deriv modelLogGap (Rm (modelCutSource i))*deriv Rm (modelCutSource i)=
      (deriv Uc (Rm (modelCutSource i))*deriv Rm (modelCutSource i))/Uc (Rm (modelCutSource i))-
        deriv Um (modelCutSource i)/Um (modelCutSource i) := by
  let s:=modelCutSource i
  have hs:=modelCutSource_closed i
  have hr : HasDerivAt Rm (deriv Rm s) s := by rw [(Rm_hasDerivAt hs).deriv]; exact Rm_hasDerivAt hs
  have hcomp:=((modelLogGap_smooth.differentiable (by simp) (Rm s)).hasDerivAt).comp s hr
  have hU:=((Uc_smooth.differentiable (by simp) (Rm s)).hasDerivAt).comp s hr
  have hM:=(Um_smooth.differentiable (by simp) s).hasDerivAt
  have hlogs:=(hU.log (Uc_pos (Rm s)).ne').fun_sub (hM.log (Um_pos hs).ne')
  have hneigh : (fun z : ℝ => modelLogGap (Rm z)) =ᶠ[𝓝 s]
      (fun z => Real.log (Uc (Rm z))-Real.log (Um z)) := by
    have hOpen : IsOpen {z : ℝ | |z|<modelInner} := isOpen_lt continuous_abs continuous_const
    filter_upwards [hOpen.mem_nhds (modelCutSource_inner i)] with z hz
    exact modelLogGap_actual hz.le
  exact (hcomp.congr_of_eventuallyEq hneigh.symm).unique hlogs
private theorem modelLogGap_deriv_at_cut (i : Fin 2) :
    deriv modelLogGap (Rm (modelCutSource i))=
      (-4*modelCutSource i)/(radialCircleSlope (Um (modelCutSource i)) (Rm (modelCutSource i))*
        Um (modelCutSource i)*deriv Rm (modelCutSource i)) := by
  let s:=modelCutSource i
  let R:=Rm s
  let U:=Um s
  let Fu:=radialCircleSlope U R
  let Fr:=radialCircleAngularSlope U R
  have hU : 0<U := Um_pos (modelCutSource_closed i)
  have hF : 0<Fu := radialCircleSlope_pos hU R
  have hR : 0<deriv Rm s := Rm_deriv_pos (modelCutSource_closed i)
  have hden : Fu*U*deriv Rm s≠0 := (mul_pos (mul_pos hF hU) hR).ne'
  have hcut : Uc R=U := Uc_modelCutSource i
  have hFc:=radialCircle_cut_source_deriv i
  change Fu*deriv Um s+Fr*deriv Rm s=4*s at hFc
  have hBc:=Uc_deriv_relation R
  rw [hcut] at hBc
  change Fu*deriv Uc R+Fr=0 at hBc
  have hD:=modelLogGap_comp_deriv_at_cut i
  rw [hcut] at hD
  change deriv modelLogGap R*deriv Rm s=(deriv Uc R*deriv Rm s)/U-deriv Um s/U at hD
  have hmul : deriv modelLogGap R*deriv Rm s*U=deriv Uc R*deriv Rm s-deriv Um s := by
    rw [← sub_div] at hD
    exact (eq_div_iff hU.ne').mp hD
  apply (eq_div_iff hden).mpr
  calc
    deriv modelLogGap R*(Fu*U*deriv Rm s)=Fu*(deriv modelLogGap R*deriv Rm s*U) := by ring
    _=Fu*(deriv Uc R*deriv Rm s-deriv Um s) := by rw [hmul]
    _=(Fu*deriv Uc R)*deriv Rm s-Fu*deriv Um s := by ring
    _=(-Fr)*deriv Rm s-Fu*deriv Um s := by rw [show Fu*deriv Uc R= -Fr by linarith [hBc]]
    _= -(Fu*deriv Um s+Fr*deriv Rm s) := by ring
    _= -4*s := by rw [hFc]; ring

private def targetLogGap (r : ℝ) : ℝ := Real.log (B (angularClock r))-Real.log (At (angularClock r))
private theorem targetLogGap_smooth : ContDiff ℝ ∞ targetLogGap :=
  ((B_smooth.log (fun r => (B_pos r).ne')).comp angularClock_smooth).sub
    ((At_smooth.log (fun r => (by linarith [At_gt_four r] : At r≠0))).comp angularClock_smooth)
private theorem angularClock_cutSource (i : Fin 2) :
    angularClock (Rm (modelCutSource i))= ![-targetCutRadial,targetCutRadial] i := by
  fin_cases i
  · exact angularClock_two_cuts.2
  · exact angularClock_two_cuts.1
private theorem angularClock_cutSource_abs (i : Fin 2) :
    |angularClock (Rm (modelCutSource i))|=targetCutRadial := by
  rw [angularClock_cutSource]
  fin_cases i <;> simp [abs_of_pos (by linarith [targetCutRadial_bounds.1] : 0<targetCutRadial)]
private theorem targetLogGap_cutSource (i : Fin 2) : targetLogGap (Rm (modelCutSource i))=0 := by
  rw [targetLogGap,angularClock_cutSource]
  fin_cases i
  · change Real.log (B (-targetCutRadial))-Real.log (At (-targetCutRadial))=0
    rw [B_cuts.1,sub_self]
  · change Real.log (B targetCutRadial)-Real.log (At targetCutRadial)=0
    rw [B_cuts.2,sub_self]
private theorem targetLogGap_hasDerivAt_cut (i : Fin 2) : HasDerivAt targetLogGap
    (-2*C (angularClock (Rm (modelCutSource i)))*angularClock (Rm (modelCutSource i))*
      deriv angularClock (Rm (modelCutSource i))) (Rm (modelCutSource i)) := by
  let r:=Rm (modelCutSource i)
  have hG:=(angularClock_smooth.differentiable (by simp) r).hasDerivAt
  have hC:=((C_smooth.differentiable (by simp) (angularClock r)).hasDerivAt).comp r hG
  have hS:=(hasDerivAt_const r (targetCutRadial^2)).fun_sub (hG.pow 2)
  have hp:=hC.fun_mul hS
  have hcut : (angularClock r)^2=targetCutRadial^2 := by
    have h:=angularClock_cutSource_abs i
    change |angularClock r|=targetCutRadial at h
    have hs:=congrArg (fun a : ℝ => a^2) h
    rwa [sq_abs] at hs
  have hneigh : ∀ᶠ z in 𝓝 r,|angularClock z|<boundaryInner := by
    have hOpen : IsOpen {z : ℝ | |angularClock z|<boundaryInner} :=
      isOpen_lt angularClock_smooth.continuous.abs continuous_const
    apply hOpen.mem_nhds
    change |angularClock (Rm (modelCutSource i))|<boundaryInner
    rw [angularClock_cutSource_abs]
    exact boundary_radii.2.1
  have he : targetLogGap =ᶠ[𝓝 r] (fun z : ℝ => C (angularClock z)*(targetCutRadial^2-(angularClock z)^2)) := by
    filter_upwards [hneigh] with z hz
    rw [targetLogGap,B_star hz.le]
    exact Bstar_log_difference (angularClock z)
  convert hp.congr_of_eventuallyEq he using 1
  dsimp [r] at hcut ⊢
  norm_num
  rw [hcut]
  ring
private theorem targetLogGap_deriv_at_cut (i : Fin 2) :
    deriv targetLogGap (Rm (modelCutSource i))=
    -2*C (angularClock (Rm (modelCutSource i)))*angularClock (Rm (modelCutSource i))*
      deriv angularClock (Rm (modelCutSource i)) := (targetLogGap_hasDerivAt_cut i).deriv

private def modelCutDenominator (i : Fin 2) : ℝ :=
  radialCircleSlope (Um (modelCutSource i)) (Rm (modelCutSource i))*
    Um (modelCutSource i)*deriv Rm (modelCutSource i)
private theorem modelCutDenominator_pos (i : Fin 2) : 0<modelCutDenominator i :=
  mul_pos (mul_pos (radialCircleSlope_pos (Um_pos (modelCutSource_closed i)) _)
    (Um_pos (modelCutSource_closed i))) (Rm_deriv_pos (modelCutSource_closed i))
private theorem modelLogGap_deriv_lower_pos : 0<deriv modelLogGap (-modelCutRadial) := by
  have he:=modelLogGap_deriv_at_cut (0:Fin 2)
  change deriv modelLogGap (Rm (-modelCutClock))=(-4*(-modelCutClock))/modelCutDenominator 0 at he
  rw [Rm_modelCut_reflect] at he
  rw [he]
  exact div_pos (by linarith [modelCutClock_bounds.1]) (modelCutDenominator_pos 0)
private theorem modelLogGap_deriv_upper_neg : deriv modelLogGap modelCutRadial<0 := by
  have he:=modelLogGap_deriv_at_cut (1:Fin 2)
  change deriv modelLogGap modelCutRadial=(-4*modelCutClock)/modelCutDenominator 1 at he
  rw [he]
  exact div_neg_of_neg_of_pos (by linarith [modelCutClock_bounds.1]) (modelCutDenominator_pos 1)
private theorem angularClock_deriv_pos (r : ℝ) : 0<deriv angularClock r := by
  rw [(angularClock_hasDerivAt r).deriv]
  exact angularDensity_pos r
private theorem targetLogGap_deriv_lower_pos : 0<deriv targetLogGap (-modelCutRadial) := by
  have he:=targetLogGap_deriv_at_cut (0:Fin 2)
  change deriv targetLogGap (Rm (-modelCutClock))=
    -2*C (angularClock (Rm (-modelCutClock)))*angularClock (Rm (-modelCutClock))*deriv angularClock (Rm (-modelCutClock)) at he
  rw [Rm_modelCut_reflect,angularClock_cut_radials.1] at he
  rw [he]
  have hc:=C_pos (-targetCutRadial)
  have hg:=angularClock_deriv_pos (-modelCutRadial)
  have hr : 0<targetCutRadial := by linarith [targetCutRadial_bounds.1]
  have hcoeff : -2*C (-targetCutRadial)*(-targetCutRadial)*deriv angularClock (-modelCutRadial)=
      2*(C (-targetCutRadial)*targetCutRadial)*deriv angularClock (-modelCutRadial) := by ring
  rw [hcoeff]
  positivity
private theorem targetLogGap_deriv_upper_neg : deriv targetLogGap modelCutRadial<0 := by
  have he:=targetLogGap_deriv_at_cut (1:Fin 2)
  change deriv targetLogGap modelCutRadial=
    -2*C (angularClock modelCutRadial)*angularClock modelCutRadial*deriv angularClock modelCutRadial at he
  rw [angularClock_cut_radials.2] at he
  rw [he]
  have hp:=mul_pos (mul_pos (C_pos targetCutRadial) (by linarith [targetCutRadial_bounds.1] : 0<targetCutRadial))
    (angularClock_deriv_pos modelCutRadial)
  nlinarith
private theorem modelLogGap_deriv_cut_ne_zero (i : Fin 2) : deriv modelLogGap (Rm (modelCutSource i))≠0 := by
  fin_cases i
  · simpa [modelCutSource,Rm_modelCut_reflect] using modelLogGap_deriv_lower_pos.ne'
  · exact modelLogGap_deriv_upper_neg.ne
private theorem targetLogGap_deriv_cut_ne_zero (i : Fin 2) : deriv targetLogGap (Rm (modelCutSource i))≠0 := by
  fin_cases i
  · simpa [modelCutSource,Rm_modelCut_reflect] using targetLogGap_deriv_lower_pos.ne'
  · exact targetLogGap_deriv_upper_neg.ne
private theorem cutDerivativeRatio_pos (i : Fin 2) :
    0<deriv targetLogGap (Rm (modelCutSource i))/deriv modelLogGap (Rm (modelCutSource i)) := by
  fin_cases i
  · simpa [modelCutSource,Rm_modelCut_reflect] using
      div_pos targetLogGap_deriv_lower_pos modelLogGap_deriv_lower_pos
  · exact div_pos_of_neg_of_neg targetLogGap_deriv_upper_neg modelLogGap_deriv_upper_neg

private def ratioDomain : Set ℝ := {r : ℝ | |modelInverse r|<modelInner}
private theorem ratioDomain_open : IsOpen ratioDomain := isOpen_lt modelInverse_smooth.continuous.abs continuous_const
private theorem ratioDomain_source (r : ℝ) (hr : r∈ratioDomain) :
    modelInverse r∈Icc (-11:ℝ) 11 ∧ r=Rm (modelInverse r) := by
  have hs : |modelInverse r|<modelInner := hr
  have hb:=abs_lt.mp hs
  have hs11 : modelInverse r∈Icc (-11:ℝ) 11 := by norm_num [modelInner] at hb; constructor <;> linarith [hb.1,hb.2]
  refine ⟨hs11,?_⟩
  rw [← modelClock_actual hs.le,modelClock_modelInverse]
private theorem explicitDiagonal_norm_inside {s : ℝ} (hs : |s|<modelCutClock) :
    s^2+(s-explicitCutoff s/4)^2<25 := by
  by_cases hc : |s|≤3/2
  · linarith [explicitDiagonal_norm_central hc]
  rw [explicitDiagonal_norm_outer (le_of_not_ge hc)]
  nlinarith [sq_abs s,abs_nonneg s,modelCutClock_bounds.1,modelCutClock_sq]
private theorem explicitDiagonal_norm_outside {s : ℝ} (hs : modelCutClock < |s|) :
    25<s^2+(s-explicitCutoff s/4)^2 := by
  rw [explicitDiagonal_norm_outer (by linarith [modelCutClock_bounds.1])]
  nlinarith [sq_abs s,abs_nonneg s,modelCutClock_bounds.1,modelCutClock_sq]
private theorem modelLogGap_source_pos {s : ℝ} (hs : |s|≤modelInner) (hcut : |s|<modelCutClock) :
    0<modelLogGap (Rm s) := by
  have hb:=abs_le.mp hs
  have hs11 : s∈Icc (-11:ℝ) 11 := by norm_num [modelInner] at hb; constructor <;> linarith [hb.1,hb.2]
  have hF : radialCircle (Um s) (Rm s)<25 := by rw [radialCircle_explicitDiagonal hs11]; exact explicitDiagonal_norm_inside hcut
  have hU := (radialCircle_lt_iff (Um_pos hs11)).mp hF
  rw [modelLogGap_actual hs]
  linarith [Real.log_lt_log (Um_pos hs11) hU]
private theorem modelLogGap_source_neg {s : ℝ} (hs : |s|≤modelInner) (hcut : modelCutClock < |s|) :
    modelLogGap (Rm s)<0 := by
  have hb:=abs_le.mp hs
  have hs11 : s∈Icc (-11:ℝ) 11 := by norm_num [modelInner] at hb; constructor <;> linarith [hb.1,hb.2]
  have hF : radialCircle (Uc (Rm s)) (Rm s)<radialCircle (Um s) (Rm s) := by
    rw [Uc_spec,radialCircle_explicitDiagonal hs11]
    exact explicitDiagonal_norm_outside hcut
  have hU := ((radialCircle_strictMonoOn (Rm s)).lt_iff_lt (Uc_pos (Rm s)).le (Um_pos hs11).le).mp hF
  rw [modelLogGap_actual hs]
  linarith [Real.log_lt_log (Uc_pos (Rm s)) hU]
private theorem modelLogGap_source_zero_iff {s : ℝ} (hs : |s|≤modelInner) :
    modelLogGap (Rm s)=0 ↔ s= -modelCutClock ∨ s=modelCutClock := by
  have hb:=abs_le.mp hs
  have hs11 : s∈Icc (-11:ℝ) 11 := by norm_num [modelInner] at hb; constructor <;> linarith [hb.1,hb.2]
  constructor
  · intro hz
    rw [modelLogGap_actual hs,sub_eq_zero] at hz
    have hU:=Real.log_injOn_pos (Uc_pos (Rm s)) (Um_pos hs11) hz
    have hF:=Uc_spec (Rm s)
    rw [hU] at hF
    exact ((radialCircle_modelRoot_iff hs11).mp hF).symm
  · rintro (rfl|rfl)
    · rw [Rm_modelCut_reflect]
      exact modelLogGap_cut.1
    · exact modelLogGap_cut.2
private theorem modelLogGap_zero_iff {r : ℝ} (hr : r∈ratioDomain) :
    modelLogGap r=0 ↔ r= -modelCutRadial ∨ r=modelCutRadial := by
  have hs : |modelInverse r|≤modelInner := (show |modelInverse r|<modelInner from hr).le
  have hd:=ratioDomain_source r hr
  constructor
  · intro hz
    rw [hd.2] at hz
    rcases (modelLogGap_source_zero_iff hs).mp hz with hlo|hhi
    · left
      rw [hd.2,hlo,Rm_modelCut_reflect]
    · right
      rw [hd.2,hhi]
      rfl
  · rintro (rfl|rfl)
    · exact modelLogGap_cut.1
    · exact modelLogGap_cut.2
private theorem modelLogGap_ne_zero {r : ℝ} (hr : r∈ratioDomain)
    (hlo : r≠ -modelCutRadial) (hhi : r≠modelCutRadial) : modelLogGap r≠0 := by
  intro h
  rcases (modelLogGap_zero_iff hr).mp h with h|h
  · exact hlo h
  · exact hhi h

private theorem angularClock_model_inside {s : ℝ} (hs : s∈Icc (-11:ℝ) 11) (hc : |s|<modelCutClock) :
    |angularClock (Rm s)|<targetCutRadial := by
  have hb:=abs_lt.mp hc
  have hlow:=Rm_strictMonoOn (modelCutSource_closed 0) hs hb.1
  have hhigh:=Rm_strictMonoOn hs (modelCutSource_closed 1) hb.2
  have hlo:=angularClock_strictMono hlow
  have hhi:=angularClock_strictMono hhigh
  change angularClock (Rm (-modelCutClock))<angularClock (Rm s) at hlo
  change angularClock (Rm s)<angularClock (Rm modelCutClock) at hhi
  rw [angularClock_two_cuts.2] at hlo
  rw [angularClock_two_cuts.1] at hhi
  exact abs_lt.mpr ⟨hlo,hhi⟩
private theorem angularClock_model_outside {s : ℝ} (hs : s∈Icc (-11:ℝ) 11) (hc : modelCutClock < |s|) :
    targetCutRadial < |angularClock (Rm s)| := by
  rcases lt_abs.mp hc with hpos|hneg
  · have h:=angularClock_strictMono (Rm_strictMonoOn (modelCutSource_closed 1) hs hpos)
    change angularClock (Rm modelCutClock)<angularClock (Rm s) at h
    rw [angularClock_two_cuts.1] at h
    exact h.trans_le (le_abs_self _)
  · have hslo : s< -modelCutClock := by linarith
    have h:=angularClock_strictMono (Rm_strictMonoOn hs (modelCutSource_closed 0) hslo)
    change angularClock (Rm s)<angularClock (Rm (-modelCutClock)) at h
    rw [angularClock_two_cuts.2] at h
    exact (show targetCutRadial< -angularClock (Rm s) by linarith).trans_le (neg_le_abs _)
private theorem targetLogGap_source_pos {s : ℝ} (hs : |s|≤modelInner) (hc : |s|<modelCutClock) :
    0<targetLogGap (Rm s) := by
  have hb:=abs_le.mp hs
  have hs11 : s∈Icc (-11:ℝ) 11 := by norm_num [modelInner] at hb; constructor <;> linarith [hb.1,hb.2]
  have hB:=B_inside (angularClock_model_inside hs11 hc)
  unfold targetLogGap
  have hAt : 0<At (angularClock (Rm s)) := by linarith [At_gt_four (angularClock (Rm s))]
  linarith [Real.log_lt_log hAt hB]
private theorem targetLogGap_source_neg {s : ℝ} (hs : |s|≤modelInner) (hc : modelCutClock < |s|) :
    targetLogGap (Rm s)<0 := by
  have hb:=abs_le.mp hs
  have hs11 : s∈Icc (-11:ℝ) 11 := by norm_num [modelInner] at hb; constructor <;> linarith [hb.1,hb.2]
  have hG : |angularClock (Rm s)|<4 := by rw [angularClock_actual_padded hs]; exact targetRadialClock_inner_abs hs
  have hB:=B_outside_middle (angularClock_model_outside hs11 hc) hG.le
  unfold targetLogGap
  linarith [Real.log_lt_log (B_pos (angularClock (Rm s))) hB]
private theorem actualRatio_pos {r : ℝ} (hr : r∈ratioDomain)
    (hlo : r≠ -modelCutRadial) (hhi : r≠modelCutRadial) : 0<targetLogGap r/modelLogGap r := by
  let s:=modelInverse r
  have hs : |s|≤modelInner := (show |modelInverse r|<modelInner from hr).le
  have he : r=Rm s := (ratioDomain_source r hr).2
  by_cases hinside : |s|<modelCutClock
  · rw [he]
    exact div_pos (targetLogGap_source_pos hs hinside) (modelLogGap_source_pos hs hinside)
  have heq : |s|≠modelCutClock := by
    intro hz
    have hsquare : s^2=modelCutClock^2 := by have h:=congrArg (fun a : ℝ => a^2) hz; rwa [sq_abs] at h
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsquare with hp|hn
    · apply hhi
      rw [he,hp]
      rfl
    · apply hlo
      rw [he,hn,Rm_modelCut_reflect]
  have houtside : modelCutClock < |s| := lt_of_le_of_ne (le_of_not_gt hinside) (Ne.symm heq)
  rw [he]
  exact div_pos_of_neg_of_neg (targetLogGap_source_neg hs houtside) (modelLogGap_source_neg hs houtside)

-- Actual coalescing-root extension, using the existing smooth Hadamard factor.
private def cutRadial (i : Fin 2) : ℝ := Rm (modelCutSource i)
private def otherCutRadial (i : Fin 2) : ℝ := ![modelCutRadial,-modelCutRadial] i
private theorem cutRadial_values : cutRadial 0= -modelCutRadial ∧ cutRadial 1=modelCutRadial := by
  constructor
  · exact Rm_modelCut_reflect
  · rfl
private theorem cutRadial_ne_other (i : Fin 2) : cutRadial i≠otherCutRadial i := by
  fin_cases i
  · change cutRadial 0≠otherCutRadial 0
    rw [cutRadial_values.1]
    change -modelCutRadial≠modelCutRadial
    linarith [modelCutRadial_gt_one]
  · change modelCutRadial≠ -modelCutRadial
    linarith [modelCutRadial_gt_one]
private theorem modelLogGap_cutRadial (i : Fin 2) : modelLogGap (cutRadial i)=0 := by
  fin_cases i
  · change modelLogGap (cutRadial 0)=0
    rw [cutRadial_values.1]
    exact modelLogGap_cut.1
  · exact modelLogGap_cut.2
private theorem targetLogGap_cutRadial (i : Fin 2) : targetLogGap (cutRadial i)=0 :=
  targetLogGap_cutSource i
private def cutModelFactor (i : Fin 2) (r : ℝ) : ℝ := hadamardFactor modelLogGap (cutRadial i) r (1:ℝ)
private def targetFactor (i : Fin 2) (r : ℝ) : ℝ := hadamardFactor targetLogGap (cutRadial i) r (1:ℝ)
private theorem cutModelFactor_smooth (i : Fin 2) : ContDiff ℝ ∞ (cutModelFactor i) :=
  (ContDiff.contDiff_hadamardFactor modelLogGap modelLogGap_smooth (cutRadial i)).clm_apply contDiff_const
private theorem targetFactor_smooth (i : Fin 2) : ContDiff ℝ ∞ (targetFactor i) :=
  (ContDiff.contDiff_hadamardFactor targetLogGap targetLogGap_smooth (cutRadial i)).clm_apply contDiff_const
private theorem cutModelFactor_spec (i : Fin 2) (r : ℝ) :
    modelLogGap r=(r-cutRadial i)*cutModelFactor i r := by
  have h:=ContDiff.sub_eq_hadamardFactor_apply modelLogGap (modelLogGap_smooth.of_le (by norm_num)) (cutRadial i) r
  rw [modelLogGap_cutRadial,sub_zero] at h
  calc
    modelLogGap r=hadamardFactor modelLogGap (cutRadial i) r (r-cutRadial i) := h
    _=hadamardFactor modelLogGap (cutRadial i) r ((r-cutRadial i) • (1:ℝ)) := by simp [smul_eq_mul]
    _=(r-cutRadial i) • hadamardFactor modelLogGap (cutRadial i) r (1:ℝ) := by rw [map_smul]
    _=_ := rfl
private theorem targetFactor_spec (i : Fin 2) (r : ℝ) :
    targetLogGap r=(r-cutRadial i)*targetFactor i r := by
  have h:=ContDiff.sub_eq_hadamardFactor_apply targetLogGap (targetLogGap_smooth.of_le (by norm_num)) (cutRadial i) r
  rw [targetLogGap_cutRadial,sub_zero] at h
  calc
    targetLogGap r=hadamardFactor targetLogGap (cutRadial i) r (r-cutRadial i) := h
    _=hadamardFactor targetLogGap (cutRadial i) r ((r-cutRadial i) • (1:ℝ)) := by simp [smul_eq_mul]
    _=(r-cutRadial i) • hadamardFactor targetLogGap (cutRadial i) r (1:ℝ) := by rw [map_smul]
    _=_ := rfl
private theorem cutModelFactor_at_cut (i : Fin 2) : cutModelFactor i (cutRadial i)=deriv modelLogGap (cutRadial i) := by
  rw [cutModelFactor,hadamardFactor_self]
  rfl
private theorem targetFactor_at_cut (i : Fin 2) : targetFactor i (cutRadial i)=deriv targetLogGap (cutRadial i) := by
  rw [targetFactor,hadamardFactor_self]
  rfl
private theorem cutModelFactor_at_cut_ne_zero (i : Fin 2) : cutModelFactor i (cutRadial i)≠0 := by
  rw [cutModelFactor_at_cut]
  exact modelLogGap_deriv_cut_ne_zero i
private def localRatio (r : ℝ) : ℝ :=
  if r= -modelCutRadial then deriv targetLogGap (-modelCutRadial)/deriv modelLogGap (-modelCutRadial)
  else if r=modelCutRadial then deriv targetLogGap modelCutRadial/deriv modelLogGap modelCutRadial
  else targetLogGap r/modelLogGap r
private theorem localRatio_at_cut (i : Fin 2) :
    localRatio (cutRadial i)=deriv targetLogGap (cutRadial i)/deriv modelLogGap (cutRadial i) := by
  have hne : modelCutRadial≠ -modelCutRadial := by linarith [modelCutRadial_gt_one]
  fin_cases i
  · change localRatio (cutRadial 0)=deriv targetLogGap (cutRadial 0)/deriv modelLogGap (cutRadial 0)
    rw [cutRadial_values.1]
    simp [localRatio]
  · change localRatio (cutRadial 1)=deriv targetLogGap (cutRadial 1)/deriv modelLogGap (cutRadial 1)
    rw [cutRadial_values.2]
    simp [localRatio,hne]
private theorem localRatio_away {r : ℝ} (hlo : r≠ -modelCutRadial) (hhi : r≠modelCutRadial) :
    localRatio r=targetLogGap r/modelLogGap r := by rw [localRatio,ite_eq_right hlo,ite_eq_right hhi]
private theorem localRatio_factor (i : Fin 2) {r : ℝ} (hother : r≠otherCutRadial i) :
    localRatio r=targetFactor i r/cutModelFactor i r := by
  by_cases hi : r=cutRadial i
  · subst r
    rw [localRatio_at_cut,cutModelFactor_at_cut,targetFactor_at_cut]
  have hlo : r≠ -modelCutRadial := by
    fin_cases i
    · change r≠cutRadial 0 at hi
      rwa [cutRadial_values.1] at hi
    · exact hother
  have hhi : r≠modelCutRadial := by
    fin_cases i
    · exact hother
    · change r≠cutRadial 1 at hi
      rwa [cutRadial_values.2] at hi
  rw [localRatio_away hlo hhi,targetFactor_spec i r,cutModelFactor_spec i r]
  exact mul_div_mul_left _ _ (sub_ne_zero.mpr hi)
private theorem localRatio_contDiffAt_cut (i : Fin 2) : ContDiffAt ℝ ∞ localRatio (cutRadial i) := by
  have hq : ContDiffAt ℝ ∞ (fun r : ℝ => targetFactor i r/cutModelFactor i r) (cutRadial i) :=
    (targetFactor_smooth i).contDiffAt.div (cutModelFactor_smooth i).contDiffAt (cutModelFactor_at_cut_ne_zero i)
  apply hq.congr_of_eventuallyEq
  filter_upwards [eventually_ne_nhds (cutRadial_ne_other i)] with r hr
  exact localRatio_factor i hr
private theorem localRatio_contDiffAt {r : ℝ} (hr : r∈ratioDomain) : ContDiffAt ℝ ∞ localRatio r := by
  by_cases hlo : r= -modelCutRadial
  · rw [hlo,← cutRadial_values.1]
    exact localRatio_contDiffAt_cut 0
  by_cases hhi : r=modelCutRadial
  · rw [hhi,← cutRadial_values.2]
    exact localRatio_contDiffAt_cut 1
  have hq : ContDiffAt ℝ ∞ (fun z : ℝ => targetLogGap z/modelLogGap z) r :=
    targetLogGap_smooth.contDiffAt.div modelLogGap_smooth.contDiffAt (modelLogGap_ne_zero hr hlo hhi)
  apply hq.congr_of_eventuallyEq
  filter_upwards [eventually_ne_nhds hlo,eventually_ne_nhds hhi] with z hzlo hzhi
  exact localRatio_away hzlo hzhi
private theorem localRatio_smooth_on : ContDiffOn ℝ ∞ localRatio ratioDomain :=
  ratioDomain_open.contDiffOn_iff.mpr (fun _ hr => localRatio_contDiffAt hr)
private theorem localRatio_pos {r : ℝ} (hr : r∈ratioDomain) : 0<localRatio r := by
  by_cases hlo : r= -modelCutRadial
  · rw [hlo,← cutRadial_values.1,localRatio_at_cut]
    exact cutDerivativeRatio_pos 0
  by_cases hhi : r=modelCutRadial
  · rw [hhi,← cutRadial_values.2,localRatio_at_cut]
    exact cutDerivativeRatio_pos 1
  rw [localRatio_away hlo hhi]
  exact actualRatio_pos hr hlo hhi
-- Selected actual quotient collar, then a genuine global smooth positive extension.
private def lambdaOuter : ℝ := 81/8
private theorem lambda_radii : (10:ℝ)<lambdaOuter ∧ lambdaOuter<modelInner := by norm_num [lambdaOuter,modelInner]
private def lambdaCutoff (r : ℝ) : ℝ :=
  tau ((lambdaOuter^2-(modelInverse r)^2)/(lambdaOuter^2-100))
private theorem lambdaCutoff_smooth : ContDiff ℝ ∞ lambdaCutoff :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.sub (modelInverse_smooth.pow 2)).div_const _)
private theorem lambdaCutoff_one {r : ℝ} (hr : |modelInverse r|≤10) : lambdaCutoff r=1 := by
  apply tau_one_of_one_le
  have hd : 0<lambdaOuter^2-100 := by norm_num [lambdaOuter]
  apply (le_div_iff₀ hd).mpr
  nlinarith [sq_abs (modelInverse r),abs_nonneg (modelInverse r)]
private theorem lambdaCutoff_zero {r : ℝ} (hr : lambdaOuter≤|modelInverse r|) : lambdaCutoff r=0 := by
  apply tau_zero_of_nonpos
  apply div_nonpos_of_nonpos_of_nonneg
  · nlinarith [sq_abs (modelInverse r),abs_nonneg (modelInverse r),lambda_radii.1]
  · norm_num [lambdaOuter]
private def radialLambda (r : ℝ) : ℝ := Real.exp (lambdaCutoff r*Real.log (localRatio r))
private theorem radialLambda_pos (r : ℝ) : 0<radialLambda r := Real.exp_pos _
private theorem radialLambda_smooth : ContDiff ℝ ∞ radialLambda := by
  apply contDiff_iff_contDiffAt.mpr
  intro r
  by_cases hr : r∈ratioDomain
  · exact (lambdaCutoff_smooth.contDiffAt.mul ((localRatio_contDiffAt hr).log (localRatio_pos hr).ne')).exp
  have hbound : modelInner≤|modelInverse r| := le_of_not_gt hr
  have hstrict : lambdaOuter < |modelInverse r| := lambda_radii.2.trans_le hbound
  have hopen : IsOpen {z : ℝ | lambdaOuter < |modelInverse z|} :=
    isOpen_lt continuous_const modelInverse_smooth.continuous.abs
  have he : radialLambda =ᶠ[𝓝 r] (fun _ : ℝ => (1:ℝ)) := by
    filter_upwards [hopen.mem_nhds hstrict] with z hz
    simp only [radialLambda,lambdaCutoff_zero hz.le,zero_mul,Real.exp_zero]
  exact (contDiffAt_const : ContDiffAt ℝ ∞ (fun _ : ℝ => (1:ℝ)) r).congr_of_eventuallyEq he
private theorem radialLambda_zero_cutoff {r : ℝ} (hr : lambdaOuter≤|modelInverse r|) : radialLambda r=1 := by
  simp only [radialLambda,lambdaCutoff_zero hr,zero_mul,Real.exp_zero]
private theorem radialLambda_actual {r : ℝ} (hr : |modelInverse r|≤10) : radialLambda r=localRatio r := by
  have hdom : r∈ratioDomain := by change |modelInverse r|<modelInner; linarith [lambda_radii.1,lambda_radii.2]
  rw [radialLambda,lambdaCutoff_one hr,one_mul,Real.exp_log (localRatio_pos hdom)]
private theorem radialLambda_factor {r : ℝ} (hr : |modelInverse r|≤10) :
    radialLambda r*modelLogGap r=targetLogGap r := by
  have hdom : r∈ratioDomain := by change |modelInverse r|<modelInner; linarith [lambda_radii.1,lambda_radii.2]
  by_cases hz : modelLogGap r=0
  · rcases (modelLogGap_zero_iff hdom).mp hz with hlo|hhi
    · rw [hlo,modelLogGap_cut.1,mul_zero]
      have ht : targetLogGap (-modelCutRadial)=0 := by simpa [modelCutSource,Rm_modelCut_reflect] using targetLogGap_cutSource (0:Fin 2)
      exact ht.symm
    · rw [hhi,modelLogGap_cut.2,mul_zero]
      exact (targetLogGap_cutSource (1:Fin 2)).symm
  have hlo : r≠ -modelCutRadial := by intro h; subst r; exact hz modelLogGap_cut.1
  have hhi : r≠modelCutRadial := by intro h; subst r; exact hz modelLogGap_cut.2
  rw [radialLambda_actual hr,localRatio_away hlo hhi]
  exact div_mul_cancel₀ _ hz
private theorem radialLambda_closed_source {s : ℝ} (hs : s∈Icc (-10:ℝ) 10) :
    radialLambda (Rm s)*modelLogGap (Rm s)=targetLogGap (Rm s) := by
  have hsabs : |s|≤10 := abs_le.mpr hs
  have hinv : modelInverse (Rm s)=s := by
    rw [← modelClock_actual (hsabs.trans (by norm_num [modelInner] : (10:ℝ)≤modelInner)),modelInverse_modelClock]
  apply radialLambda_factor
  rw [hinv]
  exact hsabs
private def radialShift (r : ℝ) : ℝ := Real.log (B (angularClock r))-radialLambda r*Real.log (Uc r)
private theorem radialShift_smooth : ContDiff ℝ ∞ radialShift :=
  ((B_smooth.log (fun r => (B_pos r).ne')).comp angularClock_smooth).sub
    (radialLambda_smooth.mul (Uc_smooth.log (fun r => (Uc_pos r).ne')))
private theorem radialShift_circle (r : ℝ) :
    radialLambda r*Real.log (Uc r)+radialShift r=Real.log (B (angularClock r)) := by unfold radialShift; ring
private theorem radialShift_actual {r : ℝ} (hr : |modelInverse r|≤10) :
    radialLambda r*Real.log (modelRadius r)+radialShift r=Real.log (At (angularClock r)) := by
  have h:=radialLambda_factor hr
  unfold modelLogGap targetLogGap at h
  unfold radialShift
  nlinarith
private theorem radialShift_exp_actual {r : ℝ} (hr : |modelInverse r|≤10) :
    Real.exp (radialLambda r*Real.log (modelRadius r)+radialShift r)=At (angularClock r) := by
  rw [radialShift_actual hr,Real.exp_log (by linarith [At_gt_four (angularClock r)] : 0<At (angularClock r))]
private theorem Um_axes : Um 0=q (1/4) ∧ Um (1/4)=q (1/4) := by
  constructor
  · simp [Um,explicitTheta,explicitCutoff_one (by norm_num : |(0:ℝ)|≤1),q_zero]
  · change q (1/4)+q ((1/4)*explicitCutoff (1/4)-1/4)=q (1/4)
    rw [explicitCutoff_one (by norm_num : |(1/4:ℝ)|≤1)]
    norm_num [q_zero]
private theorem modelRadius_axes : modelRadius (-1)=q (1/4) ∧ modelRadius 1=q (1/4) := by
  constructor
  · rw [← Rm_zero,modelRadius_actual (by norm_num [modelInner] : |(0:ℝ)|≤modelInner)]
    exact Um_axes.1
  · calc
      modelRadius 1=modelRadius (Rm (1/4)) := congrArg modelRadius Rm_quarter.symm
      _=Um (1/4) := modelRadius_actual (by norm_num [modelInner] : |(1/4:ℝ)|≤modelInner)
      _=q (1/4) := Um_axes.2
private theorem actualLogGap_axes : targetLogGap (-1)=modelLogGap (-1) ∧ targetLogGap 1=modelLogGap 1 := by
  constructor
  · simp only [targetLogGap,angularClock_neg_one,B_axes.1,At_axes.1,modelLogGap,Uc_axes.1,modelRadius_axes.1]
  · simp only [targetLogGap,angularClock_one,B_axes.2,At_axes.2,modelLogGap,Uc_axes.2,modelRadius_axes.2]
private theorem radialLambda_axes : radialLambda (-1)=1 ∧ radialLambda 1=1 := by
  have hlo0 : (-1:ℝ)≠ -modelCutRadial := by linarith [modelCutRadial_gt_one]
  have hhi0 : (-1:ℝ)≠modelCutRadial := by linarith [modelCutRadial_gt_one]
  have hlo1 : (1:ℝ)≠ -modelCutRadial := by linarith [modelCutRadial_gt_one]
  have hhi1 : (1:ℝ)≠modelCutRadial := by linarith [modelCutRadial_gt_one]
  have hdom0 : (-1:ℝ)∈ratioDomain := by change |modelInverse (-1)|<modelInner; rw [modelInverse_neg_one]; norm_num [modelInner]
  have hdom1 : (1:ℝ)∈ratioDomain := by change |modelInverse 1|<modelInner; rw [modelInverse_one]; norm_num [modelInner]
  constructor
  · rw [radialLambda_actual (by rw [modelInverse_neg_one]; norm_num),localRatio_away hlo0 hhi0,actualLogGap_axes.1]
    exact div_self (modelLogGap_ne_zero hdom0 hlo0 hhi0)
  · rw [radialLambda_actual (by rw [modelInverse_one]; norm_num),localRatio_away hlo1 hhi1,actualLogGap_axes.2]
    exact div_self (modelLogGap_ne_zero hdom1 hlo1 hhi1)
private theorem radialShift_axes : radialShift (-1)=0 ∧ radialShift 1=0 := by
  constructor
  · simp only [radialShift,angularClock_neg_one,B_axes.1,radialLambda_axes.1,Uc_axes.1,one_mul,sub_self]
  · simp only [radialShift,angularClock_one,B_axes.2,radialLambda_axes.2,Uc_axes.2,one_mul,sub_self]
-- A radius built from the actual native-clock collar and actual signed tail slots.
private def radialCarrierRadius : ℝ :=
  6+|modelClock (-lambdaOuter)|+|modelClock lambdaOuter|+|angularLeftPulseStart|+
    |angularRightPulseStart+tailWidth (-angularPlusOffset)|
private theorem radialCarrierRadius_bounds : (5:ℝ)<radialCarrierRadius ∧
    |modelClock (-lambdaOuter)|<radialCarrierRadius ∧ |modelClock lambdaOuter|<radialCarrierRadius ∧
    |angularLeftPulseStart|<radialCarrierRadius ∧
    |angularRightPulseStart+tailWidth (-angularPlusOffset)|<radialCarrierRadius := by
  have h0:=abs_nonneg (modelClock (-lambdaOuter))
  have h1:=abs_nonneg (modelClock lambdaOuter)
  have h2:=abs_nonneg angularLeftPulseStart
  have h3:=abs_nonneg (angularRightPulseStart+tailWidth (-angularPlusOffset))
  unfold radialCarrierRadius
  constructor
  · linarith
  constructor
  · linarith
  constructor
  · linarith
  constructor <;> linarith
private theorem radialCarrier_tail {r : ℝ} (hr : radialCarrierRadius≤|r|) :
    lambdaOuter≤|modelInverse r| ∧ angularClock r=r ∧ (5:ℝ)≤|r| := by
  have hbounds:=radialCarrierRadius_bounds
  refine ⟨?_,?_,hbounds.1.le.trans hr⟩
  · by_cases hpos : 0≤r
    · have hR : radialCarrierRadius≤r := by simpa only [abs_of_nonneg hpos] using hr
      have hclock : modelClock lambdaOuter<r :=
        (le_abs_self _).trans_lt (hbounds.2.2.1.trans_le hR)
      have hinv : lambdaOuter≤modelInverse r := by
        by_contra h
        have hlt:=modelClock_strictMono (lt_of_not_ge h)
        rw [modelClock_modelInverse] at hlt
        exact (not_lt_of_ge hclock.le) hlt
      exact hinv.trans (le_abs_self _)
    · have hR : r≤ -radialCarrierRadius := by rw [abs_of_neg (lt_of_not_ge hpos)] at hr; linarith
      have hclock : r<modelClock (-lambdaOuter) := by
        have hneg : -radialCarrierRadius< -|modelClock (-lambdaOuter)| := by linarith [hbounds.2.1]
        exact (hR.trans_lt hneg).trans_le (neg_abs_le _)
      have hinv : modelInverse r≤ -lambdaOuter := by
        by_contra h
        have hlt:=modelClock_strictMono (lt_of_not_ge h)
        rw [modelClock_modelInverse] at hlt
        exact (not_lt_of_ge hclock.le) hlt
      exact (show lambdaOuter≤ -modelInverse r by linarith).trans (neg_le_abs _)
  · by_cases hpos : 0≤r
    · have hR : radialCarrierRadius≤r := by simpa only [abs_of_nonneg hpos] using hr
      apply angularClock_right_identity
      exact (le_abs_self _).trans (hbounds.2.2.2.2.le.trans hR)
    · have hR : r≤ -radialCarrierRadius := by rw [abs_of_neg (lt_of_not_ge hpos)] at hr; linarith
      apply angularClock_left_identity
      have hneg : -radialCarrierRadius< -|angularLeftPulseStart| := by linarith [hbounds.2.2.2.1]
      exact (hR.trans_lt hneg).le.trans (neg_abs_le _)
private theorem radialLambda_tail {r : ℝ} (hr : radialCarrierRadius≤|r|) : radialLambda r=1 :=
  radialLambda_zero_cutoff (radialCarrier_tail hr).1
private theorem radialShift_tail {r : ℝ} (hr : radialCarrierRadius≤|r|) : radialShift r=0 := by
  rw [radialShift,(radialCarrier_tail hr).2.1,radialLambda_tail hr,B_circle_tail (radialCarrier_tail hr).2.2,one_mul,sub_self]
private theorem radialLambda_compact : HasCompactSupport (fun r => radialLambda r-1) := by
  apply HasCompactSupport.of_support_subset_isCompact
    (isCompact_Icc : IsCompact (Icc (-radialCarrierRadius) radialCarrierRadius))
  intro r hr
  constructor
  · by_contra h
    have hab : radialCarrierRadius≤|r| := by
      rw [abs_of_neg (by linarith [radialCarrierRadius_bounds.1] : r<0)]
      linarith
    exact hr (by change radialLambda r-1=0; rw [radialLambda_tail hab,sub_self])
  · by_contra h
    have hab : radialCarrierRadius≤|r| := by
      rw [abs_of_nonneg (by linarith [radialCarrierRadius_bounds.1] : 0≤r)]
      linarith
    exact hr (by change radialLambda r-1=0; rw [radialLambda_tail hab,sub_self])
private theorem radialShift_compact : HasCompactSupport radialShift := by
  apply HasCompactSupport.of_support_subset_isCompact
    (isCompact_Icc : IsCompact (Icc (-radialCarrierRadius) radialCarrierRadius))
  intro r hr
  constructor
  · by_contra h
    have hab : radialCarrierRadius≤|r| := by
      rw [abs_of_neg (by linarith [radialCarrierRadius_bounds.1] : r<0)]
      linarith
    exact hr (radialShift_tail hab)
  · by_contra h
    have hab : radialCarrierRadius≤|r| := by
      rw [abs_of_nonneg (by linarith [radialCarrierRadius_bounds.1] : 0≤r)]
      linarith
    exact hr (radialShift_tail hab)
private theorem angularClock_difference_compact : HasCompactSupport (fun r => angularClock r-r) := by
  apply HasCompactSupport.of_support_subset_isCompact
    (isCompact_Icc : IsCompact (Icc (-radialCarrierRadius) radialCarrierRadius))
  intro r hr
  constructor
  · by_contra h
    have hab : radialCarrierRadius≤|r| := by
      rw [abs_of_neg (by linarith [radialCarrierRadius_bounds.1] : r<0)]
      linarith
    exact hr (by change angularClock r-r=0; rw [(radialCarrier_tail hab).2.1,sub_self])
  · by_contra h
    have hab : radialCarrierRadius≤|r| := by
      rw [abs_of_nonneg (by linarith [radialCarrierRadius_bounds.1] : 0≤r)]
      linarith
    exact hr (by change angularClock r-r=0; rw [(radialCarrier_tail hab).2.1,sub_self])
private def radialPowerTime (t r : ℝ) : ℝ := 1+tau t*(radialLambda r-1)
private def radialShiftTime (t r : ℝ) : ℝ := tau t*radialShift r
private theorem radialPowerTime_pos (t r : ℝ) : 0<radialPowerTime t r := by
  have h0 : 0≤tau t := Real.smoothTransition.nonneg _
  have h1 : tau t≤1 := Real.smoothTransition.le_one _
  have hL:=radialLambda_pos r
  by_cases hz : tau t=0
  · simp [radialPowerTime,hz]
  have hp:=mul_pos (lt_of_le_of_ne h0 (Ne.symm hz)) hL
  unfold radialPowerTime
  nlinarith
private theorem radialPowerTime_joint : ContDiff ℝ ∞ (fun z : ℝ×ℝ => radialPowerTime z.1 z.2) :=
  contDiff_const.add ((Real.smoothTransition.contDiff.comp contDiff_fst).mul
    ((radialLambda_smooth.comp contDiff_snd).sub contDiff_const))
private theorem radialShiftTime_joint : ContDiff ℝ ∞ (fun z : ℝ×ℝ => radialShiftTime z.1 z.2) :=
  (Real.smoothTransition.contDiff.comp contDiff_fst).mul (radialShift_smooth.comp contDiff_snd)
private theorem radialPowerTime_zero (r : ℝ) : radialPowerTime 0 r=1 := by simp [radialPowerTime,tau]
private theorem radialPowerTime_one (r : ℝ) : radialPowerTime 1 r=radialLambda r := by simp [radialPowerTime,tau]
private theorem radialShiftTime_zero (r : ℝ) : radialShiftTime 0 r=0 := by simp [radialShiftTime,tau]
private theorem radialShiftTime_one (r : ℝ) : radialShiftTime 1 r=radialShift r := by simp [radialShiftTime,tau]
private theorem radialPowerTime_axes (t : ℝ) : radialPowerTime t (-1)=1 ∧ radialPowerTime t 1=1 := by
  simp only [radialPowerTime,radialLambda_axes.1,radialLambda_axes.2,sub_self,mul_zero,add_zero,and_self]
private theorem radialShiftTime_axes (t : ℝ) : radialShiftTime t (-1)=0 ∧ radialShiftTime t 1=0 := by
  simp only [radialShiftTime,radialShift_axes.1,radialShift_axes.2,mul_zero,and_self]

-- Literal Cartesian map on the positive axial half-plane, with its actual inverse.
private def radialFirst (t u r : ℝ) : ℝ := Real.exp (radialPowerTime t r*Real.log u+radialShiftTime t r)
private theorem radialFirst_pos (t u r : ℝ) : 0<radialFirst t u r := Real.exp_pos _
private def radialMap (t : ℝ) (x : Plane) : Plane :=
  ![radialFirst t (x 0) (x 1/x 0),radialFirst t (x 0) (x 1/x 0)*angularTime t (x 1/x 0)]
private def radialBackRatio (t : ℝ) (x : Plane) : ℝ := angularTimeInverse t (x 1/x 0)
private def radialBackLog (t : ℝ) (x : Plane) : ℝ :=
  (Real.log (x 0)-radialShiftTime t (radialBackRatio t x))/radialPowerTime t (radialBackRatio t x)
private def radialMapInverse (t : ℝ) (x : Plane) : Plane :=
  ![Real.exp (radialBackLog t x),Real.exp (radialBackLog t x)*radialBackRatio t x]
private theorem radialMap_first_pos (t : ℝ) (x : Plane) : 0<radialMap t x 0 := radialFirst_pos _ _ _
private theorem radialMapInverse_first_pos (t : ℝ) (x : Plane) : 0<radialMapInverse t x 0 := Real.exp_pos _
private theorem radialMap_ratio (t : ℝ) (x : Plane) :
    radialMap t x 1/radialMap t x 0=angularTime t (x 1/x 0) := by
  change (radialFirst t (x 0) (x 1/x 0)*angularTime t (x 1/x 0))/radialFirst t (x 0) (x 1/x 0)=_
  simp [(radialFirst_pos t (x 0) (x 1/x 0)).ne']
private theorem radialMapInverse_ratio (t : ℝ) (x : Plane) :
    radialMapInverse t x 1/radialMapInverse t x 0=radialBackRatio t x := by
  change (Real.exp (radialBackLog t x)*radialBackRatio t x)/Real.exp (radialBackLog t x)=_
  simp
private theorem radialBackRatio_after (t : ℝ) (x : Plane) :
    radialBackRatio t (radialMap t x)=x 1/x 0 := by rw [radialBackRatio,radialMap_ratio,angularTimeInverse_apply]
private theorem radialBackLog_after (t : ℝ) (x : Plane) :
    radialBackLog t (radialMap t x)=Real.log (x 0) := by
  rw [radialBackLog,radialBackRatio_after]
  change (Real.log (radialFirst t (x 0) (x 1/x 0))-radialShiftTime t (x 1/x 0))/radialPowerTime t (x 1/x 0)=Real.log (x 0)
  rw [radialFirst,Real.log_exp]
  field_simp [(radialPowerTime_pos t (x 1/x 0)).ne']
  ring
private theorem radialMapInverse_after_first (t : ℝ) {x : Plane} (hx : 0<x 0) :
    radialMapInverse t (radialMap t x) 0=x 0 := by
  change Real.exp (radialBackLog t (radialMap t x))=x 0
  rw [radialBackLog_after,Real.exp_log hx]
private theorem radialMap_after_inverse_first (t : ℝ) {x : Plane} (hx : 0<x 0) :
    radialMap t (radialMapInverse t x) 0=x 0 := by
  change radialFirst t (Real.exp (radialBackLog t x))
    (radialMapInverse t x 1/radialMapInverse t x 0)=x 0
  rw [radialMapInverse_ratio,radialFirst,Real.log_exp]
  have he : radialPowerTime t (radialBackRatio t x)*radialBackLog t x+
      radialShiftTime t (radialBackRatio t x)=Real.log (x 0) := by
    unfold radialBackLog
    field_simp [(radialPowerTime_pos t (radialBackRatio t x)).ne']
    ring
  rw [he,Real.exp_log hx]
private theorem radialMapInverse_after (t : ℝ) {x : Plane} (hx : 0<x 0) : radialMapInverse t (radialMap t x)=x := by
  ext i
  fin_cases i
  · exact radialMapInverse_after_first t hx
  · change Real.exp (radialBackLog t (radialMap t x))*radialBackRatio t (radialMap t x)=x 1
    rw [radialBackLog_after,radialBackRatio_after,Real.exp_log hx]
    field_simp [hx.ne']
private theorem radialMap_after_inverse (t : ℝ) {x : Plane} (hx : 0<x 0) : radialMap t (radialMapInverse t x)=x := by
  ext i
  fin_cases i
  · exact radialMap_after_inverse_first t hx
  · change radialMap t (radialMapInverse t x) 0*
      angularTime t (radialMapInverse t x 1/radialMapInverse t x 0)=x 1
    rw [radialMap_after_inverse_first t hx,radialMapInverse_ratio,radialBackRatio,angularTime_inverse]
    field_simp [hx.ne']
private theorem radialMap_injOn (t : ℝ) : InjOn (radialMap t) {x : Plane | 0<x 0} := by
  intro x hx y hy hxy
  have h:=congrArg (radialMapInverse t) hxy
  rwa [radialMapInverse_after t hx,radialMapInverse_after t hy] at h
private theorem radialMap_positive_range (t : ℝ) :
    radialMap t '' {x : Plane | 0<x 0}={x : Plane | 0<x 0} := by
  apply Set.Subset.antisymm
  · rintro y ⟨x,_,rfl⟩
    exact radialMap_first_pos t x
  · intro y hy
    exact ⟨radialMapInverse t y,radialMapInverse_first_pos t y,radialMap_after_inverse t hy⟩
private theorem radialMap_zero {x : Plane} (hx : 0<x 0) : radialMap 0 x=x := by
  ext i
  fin_cases i
  · change Real.exp (radialPowerTime 0 (x 1/x 0)*Real.log (x 0)+radialShiftTime 0 (x 1/x 0))=x 0
    rw [radialPowerTime_zero,radialShiftTime_zero,one_mul,add_zero,Real.exp_log hx]
  · change Real.exp (radialPowerTime 0 (x 1/x 0)*Real.log (x 0)+radialShiftTime 0 (x 1/x 0))*angularTime 0 (x 1/x 0)=x 1
    rw [radialPowerTime_zero,radialShiftTime_zero,one_mul,add_zero,Real.exp_log hx,angularTime_initial]
    field_simp [hx.ne']
private theorem radialMap_joint_at {z : ℝ×Plane} (hz : 0<z.2 0) :
    ContDiffAt ℝ ∞ (fun tx : ℝ×Plane => radialMap tx.1 tx.2) z := by
  have hu : ContDiffAt ℝ ∞ (fun tx : ℝ×Plane => tx.2 0) z :=
    ((contDiff_apply ℝ ℝ 0).comp contDiff_snd).contDiffAt
  have hv : ContDiffAt ℝ ∞ (fun tx : ℝ×Plane => tx.2 1) z :=
    ((contDiff_apply ℝ ℝ 1).comp contDiff_snd).contDiffAt
  have hr : ContDiffAt ℝ ∞ (fun tx : ℝ×Plane => tx.2 1/tx.2 0) z := hv.div hu hz.ne'
  have hp : ContDiffAt ℝ ∞ (fun tx : ℝ×Plane => (tx.1,tx.2 1/tx.2 0)) z := contDiffAt_fst.prodMk hr
  have hL := radialPowerTime_joint.contDiffAt.comp z hp
  have hc := radialShiftTime_joint.contDiffAt.comp z hp
  have hG := angularTime_smooth.contDiffAt.comp z hp
  have hU := ((hL.mul (hu.log hz.ne')).add hc).exp
  apply contDiffAt_pi.mpr
  intro i
  fin_cases i
  · exact hU
  · exact hU.mul hG
private theorem radialMapInverse_joint_at {z : ℝ×Plane} (hz : 0<z.2 0) :
    ContDiffAt ℝ ∞ (fun tx : ℝ×Plane => radialMapInverse tx.1 tx.2) z := by
  have hu : ContDiffAt ℝ ∞ (fun tx : ℝ×Plane => tx.2 0) z :=
    ((contDiff_apply ℝ ℝ 0).comp contDiff_snd).contDiffAt
  have hv : ContDiffAt ℝ ∞ (fun tx : ℝ×Plane => tx.2 1) z :=
    ((contDiff_apply ℝ ℝ 1).comp contDiff_snd).contDiffAt
  have hr := hv.div hu hz.ne'
  have hrawPair : ContDiffAt ℝ ∞ (fun tx : ℝ×Plane => (tx.1,tx.2 1/tx.2 0)) z := contDiffAt_fst.prodMk hr
  have hi := angularTimeInverse_smooth.contDiffAt.comp z hrawPair
  have hp : ContDiffAt ℝ ∞ (fun tx : ℝ×Plane => (tx.1,radialBackRatio tx.1 tx.2)) z := contDiffAt_fst.prodMk hi
  have hL := radialPowerTime_joint.contDiffAt.comp z hp
  have hc := radialShiftTime_joint.contDiffAt.comp z hp
  have hw := ((hu.log hz.ne').sub hc).div hL (radialPowerTime_pos z.1 (radialBackRatio z.1 z.2)).ne'
  have hU := hw.exp
  apply contDiffAt_pi.mpr
  intro i
  fin_cases i
  · exact hU
  · exact hU.mul hi

-- Eulerian velocity in genuine Cartesian coordinates; no polar-velocity substitution.
private def radialEta (t : ℝ) (x : Plane) : ℝ :=
  tauSlope t*((radialLambda (radialBackRatio t x)-1)*radialBackLog t x+radialShift (radialBackRatio t x))
private def radialZeta (t : ℝ) (x : Plane) : ℝ :=
  tauSlope t*(angularClock (radialBackRatio t x)-radialBackRatio t x)
private def radialRawField (tx : ℝ×Plane) : Plane :=
  ![tx.2 0*radialEta tx.1 tx.2,tx.2 1*radialEta tx.1 tx.2+tx.2 0*radialZeta tx.1 tx.2]
private theorem radialBackRatio_joint_at {z : ℝ×Plane} (hz : 0<z.2 0) :
    ContDiffAt ℝ ∞ (fun tx : ℝ×Plane => radialBackRatio tx.1 tx.2) z := by
  have hu : ContDiffAt ℝ ∞ (fun tx : ℝ×Plane => tx.2 0) z :=
    ((contDiff_apply ℝ ℝ 0).comp contDiff_snd).contDiffAt
  have hv : ContDiffAt ℝ ∞ (fun tx : ℝ×Plane => tx.2 1) z :=
    ((contDiff_apply ℝ ℝ 1).comp contDiff_snd).contDiffAt
  exact angularTimeInverse_smooth.contDiffAt.comp z (contDiffAt_fst.prodMk (hv.div hu hz.ne'))
private theorem radialBackLog_joint_at {z : ℝ×Plane} (hz : 0<z.2 0) :
    ContDiffAt ℝ ∞ (fun tx : ℝ×Plane => radialBackLog tx.1 tx.2) z := by
  have hu : ContDiffAt ℝ ∞ (fun tx : ℝ×Plane => tx.2 0) z :=
    ((contDiff_apply ℝ ℝ 0).comp contDiff_snd).contDiffAt
  have hi:=radialBackRatio_joint_at hz
  have hp : ContDiffAt ℝ ∞ (fun tx : ℝ×Plane => (tx.1,radialBackRatio tx.1 tx.2)) z := contDiffAt_fst.prodMk hi
  have hL:=radialPowerTime_joint.contDiffAt.comp z hp
  have hc:=radialShiftTime_joint.contDiffAt.comp z hp
  exact ((hu.log hz.ne').sub hc).div hL (radialPowerTime_pos z.1 (radialBackRatio z.1 z.2)).ne'
private theorem radialRawField_joint_at {z : ℝ×Plane} (hz : 0<z.2 0) : ContDiffAt ℝ ∞ radialRawField z := by
  have hu : ContDiffAt ℝ ∞ (fun tx : ℝ×Plane => tx.2 0) z :=
    ((contDiff_apply ℝ ℝ 0).comp contDiff_snd).contDiffAt
  have hv : ContDiffAt ℝ ∞ (fun tx : ℝ×Plane => tx.2 1) z :=
    ((contDiff_apply ℝ ℝ 1).comp contDiff_snd).contDiffAt
  have hi:=radialBackRatio_joint_at hz
  have hw:=radialBackLog_joint_at hz
  have hL:=radialLambda_smooth.contDiffAt.comp z hi
  have hc:=radialShift_smooth.contDiffAt.comp z hi
  have hG:=angularClock_smooth.contDiffAt.comp z hi
  have hT:=(tauSlope_smooth.comp contDiff_fst).contDiffAt (x:=z)
  have hη : ContDiffAt ℝ ∞ (fun tx : ℝ×Plane => radialEta tx.1 tx.2) z :=
    hT.mul (((hL.sub contDiffAt_const).mul hw).add hc)
  have hζ : ContDiffAt ℝ ∞ (fun tx : ℝ×Plane => radialZeta tx.1 tx.2) z := hT.mul (hG.sub hi)
  apply contDiffAt_pi.mpr
  intro i
  fin_cases i
  · exact hu.mul hη
  · exact (hv.mul hη).add (hu.mul hζ)
private theorem radialPowerTime_hasDerivAt_time (t r : ℝ) :
    HasDerivAt (fun a : ℝ => radialPowerTime a r) (tauSlope t*(radialLambda r-1)) t :=
  ((tau_hasDerivAt t).mul_const (radialLambda r-1)).const_add 1
private theorem radialShiftTime_hasDerivAt_time (t r : ℝ) :
    HasDerivAt (fun a : ℝ => radialShiftTime a r) (tauSlope t*radialShift r) t :=
  (tau_hasDerivAt t).mul_const (radialShift r)
private theorem angularTime_hasDerivAt_time (t r : ℝ) :
    HasDerivAt (fun a : ℝ => angularTime a r) (tauSlope t*(angularClock r-r)) t := by
  have hd:=(((hasDerivAt_const t (1:ℝ)).fun_sub (tau_hasDerivAt t)).mul_const r).fun_add
    ((tau_hasDerivAt t).mul_const (angularClock r))
  convert hd using 1
  · rfl
  · ring
private theorem radialFirst_hasDerivAt_time (t u r : ℝ) : HasDerivAt (fun a : ℝ => radialFirst a u r)
    (radialFirst t u r*(tauSlope t*((radialLambda r-1)*Real.log u+radialShift r))) t := by
  have hd:=(((radialPowerTime_hasDerivAt_time t r).mul_const (Real.log u)).fun_add
    (radialShiftTime_hasDerivAt_time t r)).exp
  convert hd using 1
  · rfl
  · unfold radialFirst
    ring
private theorem radialEta_after (t : ℝ) (x : Plane) :
    radialEta t (radialMap t x)=tauSlope t*((radialLambda (x 1/x 0)-1)*Real.log (x 0)+radialShift (x 1/x 0)) := by
  rw [radialEta,radialBackRatio_after,radialBackLog_after]
private theorem radialZeta_after (t : ℝ) (x : Plane) :
    radialZeta t (radialMap t x)=tauSlope t*(angularClock (x 1/x 0)-x 1/x 0) := by rw [radialZeta,radialBackRatio_after]
private theorem radialMap_hasDerivAt_time (t : ℝ) (x : Plane) :
    HasDerivAt (fun a : ℝ => radialMap a x) (radialRawField (t,radialMap t x)) t := by
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i
  · change HasDerivAt (fun a : ℝ => radialFirst a (x 0) (x 1/x 0))
      (radialFirst t (x 0) (x 1/x 0)*radialEta t (radialMap t x)) t
    rw [radialEta_after]
    exact radialFirst_hasDerivAt_time t (x 0) (x 1/x 0)
  · have hp:=(radialFirst_hasDerivAt_time t (x 0) (x 1/x 0)).fun_mul
      (angularTime_hasDerivAt_time t (x 1/x 0))
    convert hp using 1
    · rfl
    · change (radialFirst t (x 0) (x 1/x 0)*angularTime t (x 1/x 0))*radialEta t (radialMap t x)+
        radialFirst t (x 0) (x 1/x 0)*radialZeta t (radialMap t x)=_
      rw [radialEta_after,radialZeta_after]
      ring
private theorem radialRawField_zero_of_time (tx : ℝ×Plane) (ht : tx.1≤0 ∨ 1≤tx.1) : radialRawField tx=0 := by
  have hz : tauSlope tx.1=0 := ht.elim tauSlope_zero_left tauSlope_zero_right
  ext i
  fin_cases i <;> simp [radialRawField,radialEta,radialZeta,hz]
private theorem radialMap_identity_tail (t : ℝ) {x : Plane} (hx : 0<x 0)
    (hr : radialCarrierRadius≤|x 1/x 0|) : radialMap t x=x := by
  have hPower : radialPowerTime t (x 1/x 0)=1 := by simp only [radialPowerTime,radialLambda_tail hr,sub_self,mul_zero,add_zero]
  have hc : radialShiftTime t (x 1/x 0)=0 := by simp only [radialShiftTime,radialShift_tail hr,mul_zero]
  have hg : angularTime t (x 1/x 0)=x 1/x 0 := by rw [angularTime,(radialCarrier_tail hr).2.1]; ring
  ext i
  fin_cases i
  · change Real.exp (radialPowerTime t (x 1/x 0)*Real.log (x 0)+radialShiftTime t (x 1/x 0))=x 0
    rw [hPower,hc,one_mul,add_zero,Real.exp_log hx]
  · change Real.exp (radialPowerTime t (x 1/x 0)*Real.log (x 0)+radialShiftTime t (x 1/x 0))*angularTime t (x 1/x 0)=x 1
    rw [hPower,hc,one_mul,add_zero,Real.exp_log hx,hg]
    field_simp [hx.ne']

-- Actual closed middle and changing boundary traces provide the cutoff bounds.
private def radialMiddleSource (s : ℝ) : Plane := Nq ![s,s-explicitCutoff s/4]
private theorem radialMiddleSource_smooth : ContDiff ℝ ∞ radialMiddleSource := by
  apply Nq_smooth.comp
  apply contDiff_pi.mpr
  intro i
  fin_cases i
  · exact contDiff_id
  · exact contDiff_id.sub (explicitCutoff_smooth.div_const 4)
private theorem radialMiddleSource_pos {s : ℝ} (hs : s∈Icc (-10:ℝ) 10) : 0<radialMiddleSource s 0 := by
  have hs11 : s∈Icc (-11:ℝ) 11 := ⟨by linarith [hs.1],by linarith [hs.2]⟩
  rw [radialMiddleSource,Nq_explicitDiagonal hs11]
  exact Um_pos hs11
private def radialMiddleTrack (ts : ℝ×ℝ) : Plane := radialMap ts.1 (radialMiddleSource ts.2)
private theorem radialMiddleTrack_joint_at {ts : ℝ×ℝ} (hs : ts.2∈Icc (-10:ℝ) 10) :
    ContDiffAt ℝ ∞ radialMiddleTrack ts := by
  have hp : ContDiff ℝ ∞ (fun z : ℝ×ℝ => (z.1,radialMiddleSource z.2)) :=
    contDiff_fst.prodMk (radialMiddleSource_smooth.comp contDiff_snd)
  exact (radialMap_joint_at (radialMiddleSource_pos hs)).comp ts hp.contDiffAt
private def radialBoundarySource (r : ℝ) : Plane := ![Uc r,Uc r*r]
private theorem radialBoundarySource_smooth : ContDiff ℝ ∞ radialBoundarySource := by
  apply contDiff_pi.mpr
  intro i
  fin_cases i
  · exact Uc_smooth
  · exact Uc_smooth.mul contDiff_id
private theorem radialBoundarySource_pos (r : ℝ) : 0<radialBoundarySource r 0 := Uc_pos r
private def radialBoundaryTrack (tr : ℝ×ℝ) : Plane := radialMap tr.1 (radialBoundarySource tr.2)
private theorem radialBoundaryTrack_smooth : ContDiff ℝ ∞ radialBoundaryTrack := by
  apply contDiff_iff_contDiffAt.mpr
  intro tr
  have hp : ContDiff ℝ ∞ (fun z : ℝ×ℝ => (z.1,radialBoundarySource z.2)) :=
    contDiff_fst.prodMk (radialBoundarySource_smooth.comp contDiff_snd)
  exact (radialMap_joint_at (radialBoundarySource_pos tr.2)).comp tr hp.contDiffAt
private def radialTrackCarrier : Set Plane :=
  radialMiddleTrack '' (Icc (0:ℝ) 1 ×ˢ Icc (-10:ℝ) 10) ∪
    radialBoundaryTrack '' (Icc (0:ℝ) 1 ×ˢ Icc (-radialCarrierRadius) radialCarrierRadius)
private theorem radialTrackCarrier_compact : IsCompact radialTrackCarrier := by
  have hM : ContinuousOn radialMiddleTrack (Icc (0:ℝ) 1 ×ˢ Icc (-10:ℝ) 10) :=
    fun ts hts => (radialMiddleTrack_joint_at hts.2).continuousAt.continuousWithinAt
  exact ((isCompact_Icc.prod isCompact_Icc).image_of_continuousOn hM).union
    ((isCompact_Icc.prod isCompact_Icc).image_of_continuousOn radialBoundaryTrack_smooth.continuous.continuousOn)
private theorem radialTrackCarrier_nonempty : radialTrackCarrier.Nonempty := by
  refine ⟨radialMiddleTrack (0,0),Or.inl ⟨(0,0),?_,rfl⟩⟩
  constructor <;> constructor <;> norm_num
private theorem radialTrackCarrier_pos {x : Plane} (hx : x∈radialTrackCarrier) : 0<x 0 := by
  rcases hx with ⟨ts,_,rfl⟩|⟨tr,_,rfl⟩
  · exact radialMap_first_pos _ _
  · exact radialMap_first_pos _ _
private def planeSquareNorm (x : Plane) : ℝ := x 0^2+x 1^2
private theorem planeSquareNorm_smooth : ContDiff ℝ ∞ planeSquareNorm :=
  ((contDiff_apply ℝ ℝ 0).pow 2).add ((contDiff_apply ℝ ℝ 1).pow 2)
private theorem planeSquareNorm_nonneg (x : Plane) : 0≤planeSquareNorm x := add_nonneg (sq_nonneg _) (sq_nonneg _)
private theorem radialTrackBounds_exists : ∃ b : ℝ×ℝ,0<b.1 ∧ 0<b.2 ∧
    ∀ x∈radialTrackCarrier,b.1≤x 0 ∧ planeSquareNorm x≤b.2^2 := by
  obtain ⟨xmin,hxmin,hmin⟩ := radialTrackCarrier_compact.exists_isMinOn radialTrackCarrier_nonempty
    (continuous_apply (0:Fin 2)).continuousOn
  obtain ⟨xmax,hxmax,hmax⟩ := radialTrackCarrier_compact.exists_isMaxOn radialTrackCarrier_nonempty
    planeSquareNorm_smooth.continuous.continuousOn
  have hm : 0<xmin 0 := radialTrackCarrier_pos hxmin
  have hQ : 0<1+planeSquareNorm xmax := by linarith [planeSquareNorm_nonneg xmax]
  refine ⟨(xmin 0,1+planeSquareNorm xmax),hm,hQ,?_⟩
  intro x hx
  refine ⟨hmin hx,?_⟩
  have he : planeSquareNorm x≤planeSquareNorm xmax := hmax hx
  change planeSquareNorm x≤(1+planeSquareNorm xmax)^2
  nlinarith [planeSquareNorm_nonneg xmax,sq_nonneg (planeSquareNorm xmax)]
private def radialTrackBounds : ℝ×ℝ := radialTrackBounds_exists.choose
private def radialMu : ℝ := radialTrackBounds.1
private def radialQ : ℝ := radialTrackBounds.2
private theorem radialMu_pos : 0<radialMu := radialTrackBounds_exists.choose_spec.1
private theorem radialQ_pos : 0<radialQ := radialTrackBounds_exists.choose_spec.2.1
private theorem radialTrack_lower {x : Plane} (hx : x∈radialTrackCarrier) : radialMu≤x 0 :=
  (radialTrackBounds_exists.choose_spec.2.2 x hx).1
private theorem radialTrack_upper {x : Plane} (hx : x∈radialTrackCarrier) : planeSquareNorm x≤radialQ^2 :=
  (radialTrackBounds_exists.choose_spec.2.2 x hx).2

-- Explicit multiplication preserves zero velocities off the actual compact traces.
private def radialSpaceCutoff (x : Plane) : ℝ :=
  tau ((x 0-radialMu/2)/(radialMu/2))*tau ((4*radialQ^2-planeSquareNorm x)/(3*radialQ^2))
private theorem radialSpaceCutoff_smooth : ContDiff ℝ ∞ radialSpaceCutoff :=
  (Real.smoothTransition.contDiff.comp (((contDiff_apply ℝ ℝ 0).sub contDiff_const).div_const _)).mul
    (Real.smoothTransition.contDiff.comp ((contDiff_const.sub planeSquareNorm_smooth).div_const _))
private theorem radialSpaceCutoff_one {x : Plane} (hx : x∈radialTrackCarrier) : radialSpaceCutoff x=1 := by
  have hμ : 0<radialMu/2 := by linarith [radialMu_pos]
  have hQ : 0<3*radialQ^2 := mul_pos (by norm_num) (sq_pos_of_pos radialQ_pos)
  have ha : (1:ℝ)≤(x 0-radialMu/2)/(radialMu/2) :=
    (le_div_iff₀ hμ).mpr (by linarith [radialTrack_lower hx])
  have hb : (1:ℝ)≤(4*radialQ^2-planeSquareNorm x)/(3*radialQ^2) :=
    (le_div_iff₀ hQ).mpr (by linarith [radialTrack_upper hx])
  rw [radialSpaceCutoff,tau_one_of_one_le ha,tau_one_of_one_le hb,one_mul]
private theorem radialSpaceCutoff_zero_left {x : Plane} (hx : x 0≤radialMu/2) : radialSpaceCutoff x=0 := by
  have hμ : 0≤radialMu/2 := by linarith [radialMu_pos]
  rw [radialSpaceCutoff,tau_zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith : x 0-radialMu/2≤0) hμ),zero_mul]
private theorem radialSpaceCutoff_zero_outer {x : Plane} (hx : 4*radialQ^2≤planeSquareNorm x) : radialSpaceCutoff x=0 := by
  rw [radialSpaceCutoff,tau_zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
    (by linarith : 4*radialQ^2-planeSquareNorm x≤0) (by positivity : 0≤3*radialQ^2)),mul_zero]
private def radialFieldZ (tx : ℝ×Plane) : Plane :=
  if 0<tx.2 0 then radialSpaceCutoff tx.2 • radialRawField tx else 0
private theorem radialFieldZ_zero_left {tx : ℝ×Plane} (hx : tx.2 0≤radialMu/2) : radialFieldZ tx=0 := by
  unfold radialFieldZ
  split_ifs
  · rw [radialSpaceCutoff_zero_left hx,zero_smul]
  · rfl
private theorem radialFieldZ_zero_outer {tx : ℝ×Plane} (hx : 4*radialQ^2≤planeSquareNorm tx.2) : radialFieldZ tx=0 := by
  unfold radialFieldZ
  split_ifs
  · rw [radialSpaceCutoff_zero_outer hx,zero_smul]
  · rfl
private theorem radialFieldZ_zero_time (tx : ℝ×Plane) (ht : tx.1≤0 ∨ 1≤tx.1) : radialFieldZ tx=0 := by
  unfold radialFieldZ
  split_ifs
  · rw [radialRawField_zero_of_time tx ht,smul_zero]
  · rfl
private theorem radialFieldZ_smooth : ContDiff ℝ ∞ radialFieldZ := by
  apply contDiff_iff_contDiffAt.mpr
  intro tx
  have hc : ContDiffAt ℝ ∞ (fun p : ℝ×Plane => p.2 0) tx :=
    ((contDiff_apply ℝ ℝ 0).comp contDiff_snd).contDiffAt
  by_cases hp : 0<tx.2 0
  · have hs := (radialSpaceCutoff_smooth.comp contDiff_snd).contDiffAt (x:=tx)
    have hF := hs.smul (radialRawField_joint_at hp)
    apply hF.congr_of_eventuallyEq
    have hopen : IsOpen {p : ℝ×Plane | 0<p.2 0} :=
      isOpen_lt continuous_const ((continuous_apply (0:Fin 2)).comp continuous_snd)
    filter_upwards [hopen.mem_nhds hp] with p hpos
    simp [radialFieldZ,hpos]
  have hlow : tx.2 0<radialMu/2 := by linarith [le_of_not_gt hp,radialMu_pos]
  have hopen : IsOpen {p : ℝ×Plane | p.2 0<radialMu/2} :=
    isOpen_lt ((continuous_apply (0:Fin 2)).comp continuous_snd) continuous_const
  have he : radialFieldZ =ᶠ[𝓝 tx] (fun _ : ℝ×Plane => (0:Plane)) := by
    filter_upwards [hopen.mem_nhds hlow] with p hpos
    exact radialFieldZ_zero_left hpos.le
  exact (contDiffAt_const : ContDiffAt ℝ ∞ (fun _ : ℝ×Plane => (0:Plane)) tx).congr_of_eventuallyEq he
private theorem radialFieldZ_support_bound : Function.support radialFieldZ⊆
    Icc (0:ℝ) 1 ×ˢ Metric.closedBall (0:Plane) (2*radialQ) := by
  intro tx htx
  have ht : tx.1∈Icc (0:ℝ) 1 := by
    constructor
    · by_contra h
      exact htx (radialFieldZ_zero_time tx (Or.inl (le_of_not_ge h)))
    · by_contra h
      exact htx (radialFieldZ_zero_time tx (Or.inr (le_of_not_ge h)))
  have hb : planeSquareNorm tx.2≤4*radialQ^2 := by
    by_contra h
    exact htx (radialFieldZ_zero_outer (le_of_not_ge h))
  refine ⟨ht,?_⟩
  rw [Metric.mem_closedBall,dist_zero_right]
  apply (pi_norm_le_iff_of_nonneg (by linarith [radialQ_pos] : 0≤2*radialQ)).mpr
  intro i
  fin_cases i <;> rw [Real.norm_eq_abs]
  · change |tx.2 0|≤2*radialQ
    unfold planeSquareNorm at hb
    nlinarith [sq_abs (tx.2 0),abs_nonneg (tx.2 0),sq_nonneg (tx.2 1),radialQ_pos]
  · change |tx.2 1|≤2*radialQ
    unfold planeSquareNorm at hb
    nlinarith [sq_abs (tx.2 1),abs_nonneg (tx.2 1),sq_nonneg (tx.2 0),radialQ_pos]
private theorem radialFieldZ_tsupport_bound : tsupport radialFieldZ⊆
    Icc (0:ℝ) 1 ×ˢ Metric.closedBall (0:Plane) (2*radialQ) :=
  closure_minimal radialFieldZ_support_bound (isClosed_Icc.prod Metric.isClosed_closedBall)
private theorem radialFieldZ_compact : HasCompactSupport radialFieldZ :=
  HasCompactSupport.of_support_subset_isCompact
    (isCompact_Icc.prod (isCompact_closedBall (0:Plane) (2*radialQ))) radialFieldZ_support_bound
private def radialFlow (t : ℝ) : Plane ≃ₘ⟮𝓘(ℝ,Plane),𝓘(ℝ,Plane)⟯ Plane :=
  ParametricLocalMotion.flowDiffeomorph radialFieldZ radialFieldZ_smooth radialFieldZ_compact t
private theorem radialFlow_smooth : ContDiff ℝ ∞ (fun tx : ℝ×Plane => radialFlow tx.1 tx.2) :=
  ParametricLocalMotion.flowDiffeomorph_contDiff radialFieldZ radialFieldZ_smooth radialFieldZ_compact
private theorem radialFlowInverse_smooth : ContDiff ℝ ∞ (fun tx : ℝ×Plane => (radialFlow tx.1).symm tx.2) :=
  ParametricLocalMotion.flowDiffeomorph_inverse_contDiff radialFieldZ radialFieldZ_smooth radialFieldZ_compact
private theorem radialFlow_zero (x : Plane) : radialFlow 0 x=x := by
  change normedTimeDependentFlow radialFieldZ radialFieldZ_smooth radialFieldZ_compact 0 x=x
  exact normedTimeDependentFlow_zero _ _ _ _
private def radialMotion : TauCeti.Diffeotopy 𝓘(ℝ,Plane) ∞ Plane :=
  ParametricLocalMotion.scaledFlowDiffeotopy radialFieldZ radialFieldZ_smooth radialFieldZ_compact 1
private theorem radialMotion_final (x : Plane) : radialMotion.final x=radialFlow 1 x :=
  ParametricLocalMotion.scaledFlowDiffeotopy_final radialFieldZ radialFieldZ_smooth radialFieldZ_compact 1 x
-- ALL-real ODE identities for every actual CLOSED middle source and every boundary ray.
private theorem radialFieldZ_eq_raw_carrier (t : ℝ) {x : Plane} (hx : x∈radialTrackCarrier) :
    radialFieldZ (t,x)=radialRawField (t,x) := by
  simp [radialFieldZ,radialTrackCarrier_pos hx,radialSpaceCutoff_one hx]
private theorem radialFieldZ_eq_raw_zero (tx : ℝ×Plane) (hz : radialRawField tx=0) : radialFieldZ tx=radialRawField tx := by
  unfold radialFieldZ
  split_ifs
  · rw [hz,smul_zero]
  · exact hz.symm
private theorem time_outside_closed {t : ℝ} (ht : t∉Icc (0:ℝ) 1) : t≤0 ∨ 1≤t := by
  by_cases h0 : 0≤t
  · right
    by_contra h1
    exact ht ⟨h0,(lt_of_not_ge h1).le⟩
  · exact Or.inl (le_of_not_ge h0)
private theorem radialMiddleTrack_ODE {s : ℝ} (hs : s∈Icc (-10:ℝ) 10) (t : ℝ) :
    HasDerivAt (fun a : ℝ => radialMiddleTrack (a,s)) (radialFieldZ (t,radialMiddleTrack (t,s))) t := by
  have he : radialFieldZ (t,radialMiddleTrack (t,s))=radialRawField (t,radialMiddleTrack (t,s)) := by
    by_cases ht : t∈Icc (0:ℝ) 1
    · apply radialFieldZ_eq_raw_carrier
      exact Or.inl ⟨(t,s),⟨ht,hs⟩,rfl⟩
    · apply radialFieldZ_eq_raw_zero
      exact radialRawField_zero_of_time _ (time_outside_closed ht)
  rw [he]
  exact radialMap_hasDerivAt_time t (radialMiddleSource s)
private theorem radialMiddleTrack_zero {s : ℝ} (hs : s∈Icc (-10:ℝ) 10) : radialMiddleTrack (0,s)=radialMiddleSource s :=
  radialMap_zero (radialMiddleSource_pos hs)
private theorem radialFlow_middle {s : ℝ} (hs : s∈Icc (-10:ℝ) 10) (t : ℝ) :
    radialFlow t (radialMiddleSource s)=radialMiddleTrack (t,s) :=
  normedTimeDependentFlow_eq_solution radialFieldZ radialFieldZ_smooth radialFieldZ_compact
    (radialMiddleTrack_ODE hs) (radialMiddleTrack_zero hs) t
private theorem radialBoundarySource_ratio (r : ℝ) : radialBoundarySource r 1/radialBoundarySource r 0=r := by
  change (Uc r*r)/Uc r=r
  simp [(Uc_pos r).ne']
private theorem radialRawField_zero_fixed (t : ℝ) {x : Plane} (hfix : ∀ a : ℝ,radialMap a x=x) :
    radialRawField (t,x)=0 := by
  have he : (fun a : ℝ => radialMap a x)=(fun _ : ℝ => x) := funext hfix
  have ht:=radialMap_hasDerivAt_time t x
  rw [he,hfix t] at ht
  exact ht.unique (hasDerivAt_const t x)
private theorem radialBoundaryTrack_ODE (r t : ℝ) :
    HasDerivAt (fun a : ℝ => radialBoundaryTrack (a,r)) (radialFieldZ (t,radialBoundaryTrack (t,r))) t := by
  have he : radialFieldZ (t,radialBoundaryTrack (t,r))=radialRawField (t,radialBoundaryTrack (t,r)) := by
    by_cases hr : |r|≤radialCarrierRadius
    · by_cases ht : t∈Icc (0:ℝ) 1
      · apply radialFieldZ_eq_raw_carrier
        exact Or.inr ⟨(t,r),⟨ht,abs_le.mp hr⟩,rfl⟩
      · apply radialFieldZ_eq_raw_zero
        exact radialRawField_zero_of_time _ (time_outside_closed ht)
    · have hrad : radialCarrierRadius≤|radialBoundarySource r 1/radialBoundarySource r 0| := by
        rw [radialBoundarySource_ratio]
        exact le_of_not_ge hr
      have hfix : ∀ a : ℝ,radialMap a (radialBoundarySource r)=radialBoundarySource r :=
        fun a => radialMap_identity_tail a (radialBoundarySource_pos r) hrad
      have hp : radialBoundaryTrack (t,r)=radialBoundarySource r := hfix t
      apply radialFieldZ_eq_raw_zero
      rw [hp]
      exact radialRawField_zero_fixed t hfix
  rw [he]
  exact radialMap_hasDerivAt_time t (radialBoundarySource r)
private theorem radialBoundaryTrack_zero (r : ℝ) : radialBoundaryTrack (0,r)=radialBoundarySource r :=
  radialMap_zero (radialBoundarySource_pos r)
private theorem radialFlow_boundary (r t : ℝ) : radialFlow t (radialBoundarySource r)=radialBoundaryTrack (t,r) :=
  normedTimeDependentFlow_eq_solution radialFieldZ radialFieldZ_smooth radialFieldZ_compact
    (radialBoundaryTrack_ODE r) (radialBoundaryTrack_zero r) t
private theorem radialFlow_nonpositive {x : Plane} (hx : x 0≤0) (t : ℝ) : radialFlow t x=x := by
  apply normedTimeDependentFlow_eq_solution radialFieldZ radialFieldZ_smooth radialFieldZ_compact
    (γ:=fun _ : ℝ => x)
  · intro a
    have hz : radialFieldZ (a,x)=0 := radialFieldZ_zero_left (by linarith [radialMu_pos])
    rw [hz]
    exact hasDerivAt_const a x
  · rfl
private theorem radialFlow_positive {x : Plane} (hx : 0<x 0) (t : ℝ) : 0<radialFlow t x 0 := by
  by_contra hpos
  have hy : radialFlow t x 0≤0 := le_of_not_gt hpos
  have hfix := radialFlow_nonpositive hy t
  have he : radialFlow t x=x := (radialFlow t).injective hfix
  rw [he] at hy
  linarith
private theorem radialInverse_nonpositive {x : Plane} (hx : x 0≤0) (t : ℝ) : (radialFlow t).symm x=x := by
  calc
    (radialFlow t).symm x=(radialFlow t).symm (radialFlow t x) := congrArg (radialFlow t).symm (radialFlow_nonpositive hx t).symm
    _=x := (radialFlow t).symm_apply_apply x
private theorem radialInverse_positive {x : Plane} (hx : 0<x 0) (t : ℝ) : 0<(radialFlow t).symm x 0 := by
  by_contra hpos
  have hy : (radialFlow t).symm x 0≤0 := le_of_not_gt hpos
  have he:=radialFlow_nonpositive hy t
  rw [(radialFlow t).apply_symm_apply] at he
  have hz : x=(radialFlow t).symm x := he
  rw [← hz] at hy
  linarith
private theorem radialFlow_native : ContMDiff (𝓘(ℝ,ℝ).prod 𝓘(ℝ,Plane)) 𝓘(ℝ,Plane) ∞
    (fun tx : ℝ×Plane => radialFlow tx.1 tx.2) := by
  have hp : ContMDiff (𝓘(ℝ,ℝ).prod 𝓘(ℝ,Plane)) 𝓘(ℝ,ℝ×Plane) ∞ (fun tx : ℝ×Plane => (tx.1,tx.2)) :=
    (contMDiff_prod_module_iff _).mpr ⟨contMDiff_fst,contMDiff_snd⟩
  exact radialFlow_smooth.comp_contMDiff hp
private theorem radialFlowInverse_native : ContMDiff (𝓘(ℝ,ℝ).prod 𝓘(ℝ,Plane)) 𝓘(ℝ,Plane) ∞
    (fun tx : ℝ×Plane => (radialFlow tx.1).symm tx.2) := by
  have hp : ContMDiff (𝓘(ℝ,ℝ).prod 𝓘(ℝ,Plane)) 𝓘(ℝ,ℝ×Plane) ∞ (fun tx : ℝ×Plane => (tx.1,tx.2)) :=
    (contMDiff_prod_module_iff _).mpr ⟨contMDiff_fst,contMDiff_snd⟩
  exact radialFlowInverse_smooth.comp_contMDiff hp

-- The moving positive boundary is generated from the actual Cartesian formula.
private def radialBoundaryRadius (t y : ℝ) : ℝ :=
  Real.exp (radialPowerTime t (angularTimeInverse t y)*Real.log (Uc (angularTimeInverse t y))+
    radialShiftTime t (angularTimeInverse t y))
private theorem radialBoundaryRadius_pos (t y : ℝ) : 0<radialBoundaryRadius t y := Real.exp_pos _
private theorem radialBoundaryRadius_joint : ContDiff ℝ ∞ (fun z : ℝ×ℝ => radialBoundaryRadius z.1 z.2) := by
  have hp : ContDiff ℝ ∞ (fun z : ℝ×ℝ => (z.1,angularTimeInverse z.1 z.2)) :=
    contDiff_fst.prodMk angularTimeInverse_smooth
  have hL:=radialPowerTime_joint.comp hp
  have hc:=radialShiftTime_joint.comp hp
  have hU:=(Uc_smooth.log (fun r => (Uc_pos r).ne')).comp angularTimeInverse_smooth
  exact ((hL.mul hU).add hc).exp
private theorem radialBoundaryRadius_atAngular (t r : ℝ) :
    radialBoundaryRadius t (angularTime t r)=radialFirst t (Uc r) r := by
  rw [radialBoundaryRadius,angularTimeInverse_apply]
  rfl
private theorem radialBoundaryRadius_initial (r : ℝ) : radialBoundaryRadius 0 r=Uc r := by
  rw [radialBoundaryRadius,angularTimeInverse_initial,radialPowerTime_zero,radialShiftTime_zero,one_mul,add_zero,Real.exp_log (Uc_pos r)]
private theorem radialBoundaryRadius_final (r : ℝ) : radialBoundaryRadius 1 r=B r := by
  rw [radialBoundaryRadius,angularTimeInverse_final,radialPowerTime_one,radialShiftTime_one,
    radialShift_circle,angularClock_angularInverse,Real.exp_log (B_pos r)]
private theorem radialBoundaryTrack_formula (r t : ℝ) :
    radialBoundaryTrack (t,r)=![radialBoundaryRadius t (angularTime t r),
      radialBoundaryRadius t (angularTime t r)*angularTime t r] := by
  ext i
  fin_cases i
  · change radialFirst t (Uc r) (radialBoundarySource r 1/radialBoundarySource r 0)=radialBoundaryRadius t (angularTime t r)
    rw [radialBoundarySource_ratio,radialBoundaryRadius_atAngular]
  · change radialFirst t (Uc r) (radialBoundarySource r 1/radialBoundarySource r 0)*
      angularTime t (radialBoundarySource r 1/radialBoundarySource r 0)=radialBoundaryRadius t (angularTime t r)*angularTime t r
    rw [radialBoundarySource_ratio,radialBoundaryRadius_atAngular]
private theorem radialFlow_boundary_formula (r t : ℝ) :
    radialFlow t (radialBoundarySource r)=![radialBoundaryRadius t (angularTime t r),
      radialBoundaryRadius t (angularTime t r)*angularTime t r] := by
  rw [radialFlow_boundary,radialBoundaryTrack_formula]
private theorem radialFlow_boundary_range (t : ℝ) :
    radialFlow t '' Set.range radialBoundarySource=
      Set.range (fun r : ℝ => ![radialBoundaryRadius t r,radialBoundaryRadius t r*r]) := by
  apply Set.Subset.antisymm
  · rintro x ⟨_,⟨r,rfl⟩,rfl⟩
    refine ⟨angularTime t r,?_⟩
    exact (radialFlow_boundary_formula r t).symm
  · rintro x ⟨r,rfl⟩
    refine ⟨radialBoundarySource (angularTimeInverse t r),⟨angularTimeInverse t r,rfl⟩,?_⟩
    rw [radialFlow_boundary_formula,angularTime_inverse]
private theorem radialFlow_boundary_point {t : ℝ} {x : Plane} (hx : 0<x 0)
    (hb : x 0=radialBoundaryRadius t (x 1/x 0)) :
    ∃ r : ℝ,radialFlow t (radialBoundarySource r)=x := by
  refine ⟨angularTimeInverse t (x 1/x 0),?_⟩
  rw [radialFlow_boundary_formula,angularTime_inverse]
  ext i
  fin_cases i
  · exact hb.symm
  · change radialBoundaryRadius t (x 1/x 0)*(x 1/x 0)=x 1
    rw [← hb]
    field_simp [hx.ne']
private theorem radialBoundarySource_gap (r : ℝ) :
    radialBoundarySource r 0-Uc (radialBoundarySource r 1/radialBoundarySource r 0)=0 := by
  rw [radialBoundarySource_ratio]
  exact sub_self (Uc r)

-- Injection and actual boundary coverage prohibit a nonboundary source from crossing it.
private def radialSignedGap (x : Plane) (t : ℝ) : ℝ :=
  radialFlow t x 0-radialBoundaryRadius t (radialFlow t x 1/radialFlow t x 0)
private theorem radialSignedGap_initial (x : Plane) :
    radialSignedGap x 0=x 0-Uc (x 1/x 0) := by rw [radialSignedGap,radialFlow_zero,radialBoundaryRadius_initial]
private theorem radialSignedGap_continuous {x : Plane} (hx : 0<x 0) : Continuous (radialSignedGap x) := by
  have hf : Continuous (fun t : ℝ => radialFlow t x) := by
    apply continuous_iff_continuousAt.mpr
    intro t
    change ContinuousAt (fun a : ℝ => normedTimeDependentFlow radialFieldZ radialFieldZ_smooth radialFieldZ_compact a x) t
    exact (normedTimeDependentFlow_hasDerivAt radialFieldZ radialFieldZ_smooth radialFieldZ_compact x t).continuousAt
  have hu : Continuous (fun t : ℝ => radialFlow t x 0) := (continuous_apply (0:Fin 2)).comp hf
  have hv : Continuous (fun t : ℝ => radialFlow t x 1) := (continuous_apply (1:Fin 2)).comp hf
  have hr : Continuous (fun t : ℝ => radialFlow t x 1/radialFlow t x 0) :=
    hv.div hu (fun t => (radialFlow_positive hx t).ne')
  have hpr : Continuous (fun t : ℝ => (t,radialFlow t x 1/radialFlow t x 0)) :=
    @Continuous.prodMk ℝ ℝ ℝ _ _ _ (fun t : ℝ => t)
      (fun t : ℝ => radialFlow t x 1/radialFlow t x 0) continuous_id hr
  exact hu.sub (radialBoundaryRadius_joint.continuous.comp hpr)
private theorem radialSignedGap_zero_forces_initial {x : Plane} (hx : 0<x 0) {t : ℝ}
    (ht : radialSignedGap x t=0) : radialSignedGap x 0=0 := by
  have hy : radialFlow t x 0=radialBoundaryRadius t (radialFlow t x 1/radialFlow t x 0) :=
    sub_eq_zero.mp ht
  obtain ⟨r,hr⟩ := radialFlow_boundary_point (radialFlow_positive hx t) hy
  have he : radialBoundarySource r=x := (radialFlow t).injective hr
  rw [radialSignedGap_initial,← he]
  exact radialBoundarySource_gap r
private theorem radialSignedGap_ne_zero {x : Plane} (hx : 0<x 0) (h0 : radialSignedGap x 0≠0) (t : ℝ) :
    radialSignedGap x t≠0 := fun ht => h0 (radialSignedGap_zero_forces_initial hx ht)
private theorem radialSignedGap_zero_all {x : Plane} (hx : 0<x 0) (h0 : radialSignedGap x 0=0) (t : ℝ) :
    radialSignedGap x t=0 := by
  have hb : x 0=Uc (x 1/x 0) := by rw [radialSignedGap_initial,sub_eq_zero] at h0; exact h0
  have he : x=radialBoundarySource (x 1/x 0) := by
    ext i
    fin_cases i
    · exact hb
    · change x 1=Uc (x 1/x 0)*(x 1/x 0)
      rw [← hb]
      field_simp [hx.ne']
  rw [he,radialSignedGap,radialFlow_boundary_formula]
  change radialBoundaryRadius t (angularTime t (x 1/x 0))-
    radialBoundaryRadius t ((radialBoundaryRadius t (angularTime t (x 1/x 0))*angularTime t (x 1/x 0))/
      radialBoundaryRadius t (angularTime t (x 1/x 0)))=0
  simp [(radialBoundaryRadius_pos t (angularTime t (x 1/x 0))).ne']
private theorem radialSignedGap_negative {x : Plane} (hx : 0<x 0) (h0 : radialSignedGap x 0<0) (t : ℝ) :
    radialSignedGap x t<0 := by
  have hn := radialSignedGap_ne_zero hx h0.ne
  have hg : Continuous (fun a : ℝ => radialSignedGap x a/radialSignedGap x 0) :=
    (radialSignedGap_continuous hx).div_const _
  have hg0 : radialSignedGap x 0/radialSignedGap x 0=1 := div_self h0.ne
  have hp:=continuous_nonzero_pos_of_zero_one hg (fun a => div_ne_zero (hn a) h0.ne) hg0 t
  have hm:=mul_neg_of_pos_of_neg hp h0
  rwa [div_mul_cancel₀ _ h0.ne] at hm
private theorem radialSignedGap_positive {x : Plane} (hx : 0<x 0) (h0 : 0<radialSignedGap x 0) (t : ℝ) :
    0<radialSignedGap x t := by
  have hn := radialSignedGap_ne_zero hx h0.ne'
  have hg : Continuous (fun a : ℝ => radialSignedGap x a/radialSignedGap x 0) :=
    (radialSignedGap_continuous hx).div_const _
  have hg0 : radialSignedGap x 0/radialSignedGap x 0=1 := div_self h0.ne'
  have hp:=continuous_nonzero_pos_of_zero_one hg (fun a => div_ne_zero (hn a) h0.ne') hg0 t
  have hm:=mul_pos hp h0
  rwa [div_mul_cancel₀ _ h0.ne'] at hm
private theorem radialSignedGap_negative_iff {x : Plane} (hx : 0<x 0) (t : ℝ) :
    radialSignedGap x t<0 ↔ radialSignedGap x 0<0 := by
  constructor
  · intro ht
    by_cases hz : radialSignedGap x 0=0
    · rw [radialSignedGap_zero_all hx hz t] at ht
      exact False.elim ((lt_irrefl (0:ℝ)) ht)
    by_contra hneg
    have hpos : 0<radialSignedGap x 0 := lt_of_le_of_ne (le_of_not_gt hneg) (Ne.symm hz)
    linarith [radialSignedGap_positive hx hpos t]
  · exact fun h0 => radialSignedGap_negative hx h0 t

-- Exact actual open-disk image, including the nonpositive axial half fixed by Z.
private theorem inverseRadiusSquared_radial {x : Plane} (hx : 0<x 0) :
    inverseRadiusSquared x=radialCircle (x 0) (x 1/x 0) := by
  have hp : x 0*((1+x 1/x 0)/2)=(x 0+x 1)/2 := by field_simp [hx.ne']
  have hm : x 0*((1-x 1/x 0)/2)=(x 0-x 1)/2 := by field_simp [hx.ne']
  unfold inverseRadiusSquared radialCircle
  rw [hp,hm]
private theorem Nq_modelDisk_positive {x : Plane} (hx : 0<x 0) :
    x∈Nq '' modelDisk ↔ x 0<Uc (x 1/x 0) := by
  rw [Nq_modelDisk,inverseRadiusSquared_radial hx]
  exact radialCircle_lt_iff hx
private def radialMovedDomain (t : ℝ) : Set Plane :=
  {x : Plane | if 0<x 0 then x 0<radialBoundaryRadius t (x 1/x 0) else x∈Nq '' modelDisk}
private theorem radialMovedDomain_positive {x : Plane} (hx : 0<x 0) (t : ℝ) :
    x∈radialMovedDomain t ↔ x 0<radialBoundaryRadius t (x 1/x 0) := by simp [radialMovedDomain,hx]
private theorem radialMovedDomain_nonpositive {x : Plane} (hx : x 0≤0) (t : ℝ) :
    x∈radialMovedDomain t ↔ x∈Nq '' modelDisk := by
  have hp : ¬0<x 0 := not_lt.mpr hx
  simp [radialMovedDomain,hp]
private theorem radialFlow_modelDisk (t : ℝ) : radialFlow t '' (Nq '' modelDisk)=radialMovedDomain t := by
  apply Set.Subset.antisymm
  · rintro x ⟨y,hy,rfl⟩
    by_cases hp : 0<y 0
    · apply (radialMovedDomain_positive (radialFlow_positive hp t) t).mpr
      have hg0 : radialSignedGap y 0<0 := by
        rw [radialSignedGap_initial]
        exact sub_neg.mpr ((Nq_modelDisk_positive hp).mp hy)
      exact sub_neg.mp (radialSignedGap_negative hp hg0 t)
    · have hy0 : y 0≤0 := le_of_not_gt hp
      rw [radialFlow_nonpositive hy0 t]
      exact (radialMovedDomain_nonpositive hy0 t).mpr hy
  · intro x hx
    by_cases hp : 0<x 0
    · let y : Plane := (radialFlow t).symm x
      have hypos : 0<y 0 := radialInverse_positive hp t
      have hfy : radialFlow t y=x := (radialFlow t).apply_symm_apply x
      have hgt : radialSignedGap y t<0 := by
        unfold radialSignedGap
        rw [hfy]
        exact sub_neg.mpr ((radialMovedDomain_positive hp t).mp hx)
      have hg0 := (radialSignedGap_negative_iff hypos t).mp hgt
      have hy : y∈Nq '' modelDisk := by
        apply (Nq_modelDisk_positive hypos).mpr
        rw [radialSignedGap_initial] at hg0
        exact sub_neg.mp hg0
      exact ⟨y,hy,hfy⟩
    · have hx0 : x 0≤0 := le_of_not_gt hp
      exact ⟨x,(radialMovedDomain_nonpositive hx0 t).mp hx,radialFlow_nonpositive hx0 t⟩
private theorem radialFlow_final_modelDisk :
    radialFlow 1 '' (Nq '' modelDisk)=
      {x : Plane | if 0<x 0 then x 0<B (x 1/x 0) else x∈Nq '' modelDisk} := by
  rw [radialFlow_modelDisk]
  ext x
  simp only [radialMovedDomain,Set.mem_ofPred_eq,radialBoundaryRadius_final]

-- Actual axis fixation and whole CLOSED middle-coordinate matching for the raw map.
private theorem radialMap_axis_neg (t : ℝ) {u : ℝ} (hu : 0<u) : radialMap t ![u,-u]=![u,-u] := by
  have hr : -u/u=(-1:ℝ) := by field_simp [hu.ne']
  ext i
  fin_cases i
  · change Real.exp (radialPowerTime t (-u/u)*Real.log u+radialShiftTime t (-u/u))=u
    rw [hr,(radialPowerTime_axes t).1,(radialShiftTime_axes t).1,one_mul,add_zero,Real.exp_log hu]
  · change Real.exp (radialPowerTime t (-u/u)*Real.log u+radialShiftTime t (-u/u))*angularTime t (-u/u)= -u
    rw [hr,(radialPowerTime_axes t).1,(radialShiftTime_axes t).1,one_mul,add_zero,
      Real.exp_log hu,angularTime_axis_neg_one]
    ring
private theorem radialMap_axis_pos (t : ℝ) {u : ℝ} (hu : 0<u) : radialMap t ![u,u]=![u,u] := by
  have hr : u/u=(1:ℝ) := div_self hu.ne'
  ext i
  fin_cases i
  · change Real.exp (radialPowerTime t (u/u)*Real.log u+radialShiftTime t (u/u))=u
    rw [hr,(radialPowerTime_axes t).2,(radialShiftTime_axes t).2,one_mul,add_zero,Real.exp_log hu]
  · change Real.exp (radialPowerTime t (u/u)*Real.log u+radialShiftTime t (u/u))*angularTime t (u/u)=u
    rw [hr,(radialPowerTime_axes t).2,(radialShiftTime_axes t).2,one_mul,add_zero,
      Real.exp_log hu,angularTime_axis_one,mul_one]
private theorem radialFlow_fixed_raw_point {x : Plane} (hfix : ∀ a : ℝ,radialMap a x=x) (t : ℝ) : radialFlow t x=x := by
  apply normedTimeDependentFlow_eq_solution radialFieldZ radialFieldZ_smooth radialFieldZ_compact
    (γ:=fun _ : ℝ => x)
  · intro a
    have hraw : radialRawField (a,x)=0 := radialRawField_zero_fixed a hfix
    have hz : radialFieldZ (a,x)=0 := (radialFieldZ_eq_raw_zero _ hraw).trans hraw
    rw [hz]
    exact hasDerivAt_const a x
  · rfl
private theorem radialFlow_axis_neg (u t : ℝ) : radialFlow t ![u,-u]=![u,-u] := by
  by_cases hu : 0<u
  · exact radialFlow_fixed_raw_point (fun a => radialMap_axis_neg a hu) t
  · exact radialFlow_nonpositive (show (![u,-u]:Plane) 0≤0 from le_of_not_gt hu) t
private theorem radialFlow_axis_pos (u t : ℝ) : radialFlow t ![u,u]=![u,u] := by
  by_cases hu : 0<u
  · exact radialFlow_fixed_raw_point (fun a => radialMap_axis_pos a hu) t
  · exact radialFlow_nonpositive (show (![u,u]:Plane) 0≤0 from le_of_not_gt hu) t
private theorem radialFirst_actual_middle {s : ℝ} (hs : s∈Icc (-10:ℝ) 10) :
    radialFirst 1 (Um s) (Rm s)=At (Rt s) := by
  have hsabs : |s|≤10 := abs_le.mpr hs
  have hinner : |s|≤modelInner := hsabs.trans (by norm_num [modelInner] : (10:ℝ)≤modelInner)
  have hinv : modelInverse (Rm s)=s := by rw [← modelClock_actual hinner,modelInverse_modelClock]
  have hrecover:=radialShift_exp_actual (r:=Rm s) (by rw [hinv]; exact hsabs)
  rw [modelRadius_actual hinner,angularClock_model_actual hs] at hrecover
  change Real.exp (radialLambda (Rm s)*Real.log (Um s)+radialShift (Rm s))=At (Rt s) at hrecover
  simpa only [radialFirst,radialPowerTime_one,radialShiftTime_one] using hrecover
private theorem radialMiddleTrack_final {s : ℝ} (hs : s∈Icc (-10:ℝ) 10) :
    radialMiddleTrack (1,s)=![At (Rt s),At (Rt s)*Rt s] := by
  have hs11 : s∈Icc (-11:ℝ) 11 := ⟨by linarith [hs.1],by linarith [hs.2]⟩
  have hU : Um s≠0 := (Um_pos hs11).ne'
  rw [radialMiddleTrack,radialMiddleSource,Nq_explicitDiagonal hs11]
  have hr : (Um s*Rm s)/Um s=Rm s := by simp [hU]
  ext i
  fin_cases i
  · change radialFirst 1 (Um s) ((Um s*Rm s)/Um s)=At (Rt s)
    rw [hr,radialFirst_actual_middle hs]
  · change radialFirst 1 (Um s) ((Um s*Rm s)/Um s)*angularTime 1 ((Um s*Rm s)/Um s)=At (Rt s)*Rt s
    rw [hr,radialFirst_actual_middle hs,angularTime_final,angularClock_model_actual hs]
private theorem P_actual_middle {s : ℝ} (hs : s∈Icc (-10:ℝ) 10) :
    P ![At (Rt s),At (Rt s)*Rt s]=M s := by
  have hs11 : s∈Icc (-11:ℝ) 11 := ⟨by linarith [hs.1],by linarith [hs.2]⟩
  let y:=M s 1
  have hY : |y|≤Ystar := M_padded_y_bounds hs11
  have hU : 0<Ut y := by linarith [Ut_gt_four hY]
  have hK : 0<k (mu y) := k_pos _
  have hbu : b+Ut y=mu y := by unfold Ut; ring
  have hy : k (b+Ut y)*(Ut y*Rt s)=y := by
    rw [hbu]
    change k (mu y)*(Ut y*(y/(Ut y*k (mu y))))=y
    field_simp [hU.ne',hK.ne']
  have hX : M s 0=xMeven y := by
    have h:=congrFun (M_padded_coordinates hs11) 0
    have h1:=congrFun (M_padded_coordinates hs11) 1
    change M s 1=2*fM s-35 at h1
    change M s 0=xMeven (2*fM s-35) at h
    change M s 0=xMeven (M s 1)
    rwa [← h1] at h
  rw [At_actual_M hs]
  ext i
  fin_cases i
  · change b+Ut y+e*sigma (k (b+Ut y)*(Ut y*Rt s))=M s 0
    rw [hy,hbu,hX]
    unfold mu
    ring
  · exact hy
private def rawPlaneDiffeomorph : Plane ≃ₘ⟮𝓘(ℝ,Plane),𝓘(ℝ,Plane)⟯ Plane :=
  (NqDiffeomorph.trans (radialFlow 1)).trans PDiffeomorph
private theorem rawPlaneDiffeomorph_apply (x : Plane) : rawPlaneDiffeomorph x=P (radialFlow 1 (Nq x)) := rfl
private theorem rawPlane_horizontal {s : ℝ} (hs : s∈Icc (-10:ℝ) 10) : rawPlaneDiffeomorph ![s,0]=T s := by
  rw [rawPlaneDiffeomorph_apply,Nq_horizontal,radialFlow_axis_pos]
  simpa only [Nq_horizontal] using P_Nq_horizontal hs
private theorem rawPlane_vertical {s : ℝ} (hs : s∈Icc (-10:ℝ) 10) : rawPlaneDiffeomorph ![0,s]=Btm s := by
  rw [rawPlaneDiffeomorph_apply,Nq_vertical,radialFlow_axis_neg]
  simpa only [Nq_vertical] using P_Nq_vertical hs
private theorem rawPlane_middle {s : ℝ} (hs : s∈Icc (-10:ℝ) 10) :
    rawPlaneDiffeomorph ![s,s-explicitCutoff s/4]=M s := by
  rw [rawPlaneDiffeomorph_apply]
  change P (radialFlow 1 (radialMiddleSource s))=M s
  rw [radialFlow_middle hs,radialMiddleTrack_final hs]
  exact P_actual_middle hs
-- Actual global B bounds and CLOSED model preimage bounds for foreign caps.
private theorem exp_weighted_log_le {a b U w : ℝ} (ha : 0<a) (hb : 0<b) (hU : 0<U)
    (hA : a≤U) (hB : b≤U) (hw : 0≤w ∧ w≤1) :
    Real.exp ((1-w)*Real.log a+w*Real.log b)≤U := by
  have hlA:=Real.log_le_log ha hA
  have hlB:=Real.log_le_log hb hB
  rw [← Real.exp_log hU]
  apply Real.exp_le_exp.mpr
  have hA':=mul_nonneg (sub_nonneg.mpr hw.2) (sub_nonneg.mpr hlA)
  have hB':=mul_nonneg hw.1 (sub_nonneg.mpr hlB)
  nlinarith
private theorem Uc_negative_coordinate_bound (r : ℝ) : Uc r*(|r|-1)≤2*tinyRadius := by
  let a:=qInverse (Uc r*((1+r)/2))
  let d:=qInverse (Uc r*((1-r)/2))
  have hs : a^2+d^2=25 := Uc_spec r
  have ha : -5≤a := by nlinarith [sq_nonneg d]
  have hd : -5≤d := by nlinarith [sq_nonneg a]
  have hqa:=q_strictMono.monotone ha
  have hqd:=q_strictMono.monotone hd
  change q (-5)≤q (qInverse (Uc r*((1+r)/2))) at hqa
  change q (-5)≤q (qInverse (Uc r*((1-r)/2))) at hqd
  rw [q_qInverse] at hqa hqd
  by_cases hr : 0≤r
  · rw [abs_of_nonneg hr]
    change Uc r*(r-1)≤2*(-q (-5))
    nlinarith
  · rw [abs_of_neg (lt_of_not_ge hr)]
    change Uc r*(-r-1)≤2*(-q (-5))
    nlinarith
private theorem Uc_abs_four_bound {r : ℝ} (hr : 4≤|r|) : Uc r*|r|≤8*tinyRadius/3 := by
  have h:=Uc_negative_coordinate_bound r
  have hprod:=mul_nonneg (Uc_pos r).le (show 0≤|r|-4 by linarith)
  nlinarith
private theorem Uc_abs_two_bound {r : ℝ} (hr : 2≤|r|) : Uc r≤2*tinyRadius := by
  have h:=Uc_negative_coordinate_bound r
  have hprod:=mul_nonneg (Uc_pos r).le (show 0≤|r|-2 by linarith)
  nlinarith
private theorem Btiny_abs_bound (r : ℝ) : Btiny r*|r|≤tinyRadius := by
  have hσ : |r|≤sigma r := by nlinarith [sigma_sq r,sigma_pos r,sq_abs r,abs_nonneg r]
  unfold Btiny
  rw [div_mul_eq_mul_div₀]
  apply (div_le_iff₀ (sigma_pos r)).mpr
  exact mul_le_mul_of_nonneg_left hσ tinyRadius_pos.le
private theorem farBoundaryCutoff_bounds (r : ℝ) : 0≤farBoundaryCutoff r ∧ farBoundaryCutoff r≤1 :=
  ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩
private theorem B_abs_four_bound {r : ℝ} (hr : 4≤|r|) : B r*|r|≤8*tinyRadius/3 := by
  have hpos : 0< |r| := by linarith
  have hmiddle : Bmiddle r=Btiny r := Bmiddle_tiny (by linarith [boundary_radii.2.2.2])
  have hU : 0<8*tinyRadius/(3*|r|) := div_pos (mul_pos (by norm_num) tinyRadius_pos) (mul_pos (by norm_num) hpos)
  have htiny : Btiny r≤8*tinyRadius/(3*|r|) := by
    apply (le_div_iff₀ (by positivity : 0<3*|r|)).mpr
    nlinarith [Btiny_abs_bound r,tinyRadius_pos]
  have hcircle : Uc r≤8*tinyRadius/(3*|r|) := by
    apply (le_div_iff₀ (by positivity : 0<3*|r|)).mpr
    nlinarith [Uc_abs_four_bound hr]
  have hbound : B r≤8*tinyRadius/(3*|r|) := by
    rw [B,hmiddle]
    simpa only [add_comm] using exp_weighted_log_le (Uc_pos r) (Btiny_pos r) hU
      hcircle htiny (farBoundaryCutoff_bounds r)
  have hmul:=mul_le_mul_of_nonneg_right hbound hpos.le
  have hquot : 8*tinyRadius/(3*|r|)*|r|=8*tinyRadius/3 := by field_simp [hpos.ne']
  rwa [hquot] at hmul
private theorem B_global_lt_Uout (r : ℝ) : B r<Uout := by
  by_cases hr : |r|≤2
  · exact B_lt_Uout hr
  by_cases h4 : |r|≤4
  · rw [B_middle h4,Bmiddle_tiny (by linarith [boundary_radii.2.2.2])]
    exact Btiny_lt_Uout r
  have hpos : 0< |r| := by linarith [lt_of_not_ge h4]
  have hb:=B_abs_four_bound (le_of_lt (lt_of_not_ge h4))
  have hlow:=mul_le_mul_of_nonneg_left (show (4:ℝ)≤|r| by linarith) (B_pos r).le
  have hU : (1:ℝ)<Uout := by linarith [q_five_gt_twenty_three_quarters,q_five_lt_Uout]
  have ht:=tinyRadius_bound
  nlinarith
private theorem q_lower_in_model {s : ℝ} (hs : |s|<5) : -cneg*|s|≤q s := by
  by_cases hneg : s≤0
  · have hI : s∈Icc (-11:ℝ) 0 := ⟨by linarith [(abs_lt.mp hs).1],hneg⟩
    have h:=q_negative_value_bound hI
    linarith [(abs_le.mp h).1]
  have hq : 0≤q s := by simpa only [q_zero] using q_strictMono.monotone (le_of_lt (lt_of_not_ge hneg))
  have hprod : 0≤cneg*|s| := mul_nonneg (by norm_num [cneg]) (abs_nonneg _)
  linarith
private theorem Nq_modelDisk_nonpositive_bounds {x : Plane} (hx : x∈Nq '' modelDisk) (hu : x 0≤0) :
    -(19/200:ℝ)<x 0 ∧ |x 1|≤2*tinyRadius := by
  obtain ⟨a,ha,rfl⟩:=hx
  change a 0^2+a 1^2<25 at ha
  have ha0 : |a 0|<5 := by nlinarith [sq_abs (a 0),abs_nonneg (a 0),sq_nonneg (a 1)]
  have ha1 : |-a 1|<5 := by nlinarith [sq_abs (-a 1),abs_nonneg (-a 1),sq_nonneg (a 0)]
  have hsum : |a 0|+|-a 1|<15/2 := by
    have hsq:=sq_nonneg (|a 0|-|-a 1|)
    nlinarith [sq_abs (a 0),sq_abs (-a 1),abs_nonneg (a 0),abs_nonneg (-a 1)]
  have hq0:=q_lower_in_model ha0
  have hq1:=q_lower_in_model ha1
  have hsumprod:=mul_lt_mul_of_pos_left hsum (by norm_num [cneg] : 0<cneg)
  change q (a 0)+q (-a 1)≤0 at hu
  constructor
  · change -(19/200:ℝ)<q (a 0)+q (-a 1)
    norm_num [cneg] at hq0 hq1 hsumprod
    linarith
  · have hq0lo : -tinyRadius≤q (a 0) := by
      have h:=q_strictMono.monotone (show (-5:ℝ)≤a 0 by linarith [(abs_lt.mp ha0).1])
      simpa only [tinyRadius,neg_neg] using h
    have hq1lo : -tinyRadius≤q (-a 1) := by
      have h:=q_strictMono.monotone (show (-5:ℝ)≤-a 1 by linarith [(abs_lt.mp ha1).1])
      simpa only [tinyRadius,neg_neg] using h
    change |q (a 0)-q (-a 1)|≤2*tinyRadius
    exact abs_le.mpr ⟨by linarith,by linarith⟩
-- Entire actual raw disk image lies between the cap wings and below both spans.
private theorem radialTarget_positive {x : Plane} (hx : x∈radialMovedDomain 1) (hu : 0<x 0) :
    x 0<B (x 1/x 0) := by
  have h:=(radialMovedDomain_positive hu 1).mp hx
  rwa [radialBoundaryRadius_final] at h
private theorem radialTarget_nonpositive {x : Plane} (hx : x∈radialMovedDomain 1) (hu : x 0≤0) :
    x∈Nq '' modelDisk := (radialMovedDomain_nonpositive hu 1).mp hx
private theorem P_radialTarget_y_bound {x : Plane} (hx : x∈radialMovedDomain 1) : |P x 1|<7 := by
  have hk : 0<k (b+x 0) := k_pos _
  have hk40 : k (b+x 0)≤40 := k_le_forty _
  change |k (b+x 0)*x 1|<7
  rw [abs_mul,abs_of_pos hk]
  by_cases hu : 0<x 0
  · let r:=x 1/x 0
    have huv : x 0*r=x 1 := by dsimp [r]; field_simp [hu.ne']
    have hvabs : |x 1|=x 0*|r| := by rw [←huv,abs_mul,abs_of_pos hu]
    have hB : x 0<B r := radialTarget_positive hx hu
    by_cases hr2 : |r|≤2
    · have hku:=k_positive_radial_bound hu
      have hprod:=mul_le_mul hku.2 hr2 (abs_nonneg r) (by norm_num : (0:ℝ)≤3)
      have heq : k (b+x 0)*|x 1|=(x 0*k (b+x 0))*|r| := by rw [hvabs]; ring
      rw [heq]
      linarith
    by_cases hr4 : |r|≤4
    · have htiny : B r=Btiny r := by
        rw [B_middle hr4,Bmiddle_tiny (by linarith [boundary_radii.2.2.2])]
      rw [htiny] at hB
      have hpos : 0< |r| := by linarith [lt_of_not_ge hr2]
      have hprod:=mul_lt_mul_of_pos_right hB hpos
      have hv : |x 1|<tinyRadius := by rw [hvabs]; exact hprod.trans_le (Btiny_abs_bound r)
      have hprodK:=mul_le_mul_of_nonneg_right hk40 (abs_nonneg (x 1))
      have hprodV:=mul_lt_mul_of_pos_left hv (by norm_num : (0:ℝ)<40)
      nlinarith [tinyRadius_bound]
    · have hpos : 0< |r| := by linarith [lt_of_not_ge hr4]
      have hprod:=mul_lt_mul_of_pos_right hB hpos
      have hv : |x 1|<8*tinyRadius/3 := by
        rw [hvabs]
        exact hprod.trans_le (B_abs_four_bound (le_of_lt (lt_of_not_ge hr4)))
      have hprodK:=mul_le_mul_of_nonneg_right hk40 (abs_nonneg (x 1))
      have hprodV:=mul_lt_mul_of_pos_left hv (by norm_num : (0:ℝ)<40)
      nlinarith [tinyRadius_bound]
  · have hb:=Nq_modelDisk_nonpositive_bounds (radialTarget_nonpositive hx (le_of_not_gt hu)) (le_of_not_gt hu)
    have hp:=mul_le_mul hk40 hb.2 (abs_nonneg (x 1)) (by norm_num : (0:ℝ)≤40)
    nlinarith [tinyRadius_bound]
private theorem e_lt_guardCap : e<guardCap := by
  have h:=e_le_guard 4
  change e≤(1/4)*guardCap at h
  linarith [guardCap_pos]
private theorem P_radialTarget_x_lower {x : Plane} (hx : x∈radialMovedDomain 1) : -(57/20:ℝ)<P x 0 := by
  have he : 0<e*sigma (k (b+x 0)*x 1) := mul_pos e_pos (sigma_pos _)
  change -(57/20:ℝ)<b+x 0+e*sigma (k (b+x 0)*x 1)
  by_cases hu : 0<x 0
  · unfold b at he ⊢
    linarith [e_le_one_thousandth]
  · have hb:=Nq_modelDisk_nonpositive_bounds (radialTarget_nonpositive hx (le_of_not_gt hu)) (le_of_not_gt hu)
    unfold b at he ⊢
    linarith [e_le_one_thousandth,hb.1]
private theorem P_radialTarget_x_upper {x : Plane} (hx : x∈radialMovedDomain 1) : P x 0<4 := by
  have hY:=P_radialTarget_y_bound hx
  have hσ : sigma (P x 1)<Real.sqrt 50 := by
    have hsq:=Real.sq_sqrt (by norm_num : (0:ℝ)≤50)
    have hp:=Real.sqrt_pos.mpr (by norm_num : (0:ℝ)<50)
    nlinarith [sigma_sq (P x 1),sigma_pos (P x 1),sq_abs (P x 1),abs_nonneg (P x 1)]
  have hprod:=mul_lt_mul_of_pos_left hσ e_pos
  have hden : 0<Real.sqrt (50:ℝ)-Real.sqrt 2 :=
    sub_pos.mpr (Real.sqrt_lt_sqrt (by norm_num) (by norm_num))
  have hcap : e*(2*(Real.sqrt 50-Real.sqrt 2))<1-c0 :=
    (lt_div_iff₀ (mul_pos (by norm_num) hden)).mp e_lt_guardCap
  have hσ1 : sigma (1:ℝ)=Real.sqrt 2 := by norm_num [sigma]
  by_cases hu : 0<x 0
  · have hU:=(radialTarget_positive hx hu).trans (B_global_lt_Uout _)
    have hU' : x 0<23/4+c0-e*(Real.sqrt 2-1) := by simpa only [Uout,hσ1] using hU
    change b+x 0+e*sigma (P x 1)<4
    unfold b Uout at *
    nlinarith [c0_lt_one]
  · have hX : x 0≤0 := le_of_not_gt hu
    have hσ7 : Real.sqrt (50:ℝ)<8 := by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ)≤50),Real.sqrt_nonneg (50:ℝ)]
    have heσ : e*Real.sqrt (50:ℝ)≤(1/1000:ℝ)*8 :=
      mul_le_mul e_le_one_thousandth hσ7.le (Real.sqrt_nonneg _) (by norm_num)
    change b+x 0+e*sigma (P x 1)<4
    unfold b
    linarith [e_pos]
private def rawPhysicalDomain : Set Plane := P '' radialMovedDomain 1
private theorem rawPhysicalDomain_bounds {x : Plane} (hx : x∈rawPhysicalDomain) :
    -(57/20:ℝ)<x 0 ∧ x 0<4 ∧ |x 1|<7 := by
  obtain ⟨y,hy,rfl⟩:=hx
  exact ⟨P_radialTarget_x_lower hy,P_radialTarget_x_upper hy,P_radialTarget_y_bound hy⟩
private theorem rawPlaneDiffeomorph_modelDisk : rawPlaneDiffeomorph '' modelDisk=rawPhysicalDomain := by
  rw [rawPhysicalDomain,←radialFlow_modelDisk,Set.image_image,Set.image_image]
  rfl
private theorem topCap_not_rawPhysicalDomain {s : ℝ} (hs : s∈Icc (0:ℝ) 10) :
    TwoBoxProjection.project (TwoBoxNumeratorCaps.topCap s)∉rawPhysicalDomain := by
  intro h
  have hb:=rawPhysicalDomain_bounds h
  rcases TwoBoxNumeratorCaps.topCap_cases hs with ⟨hr,he⟩ | ⟨hr,he⟩ | ⟨hr,he⟩
  · have hright:=(TwoBoxNumeratorCaps.rightCorner_bounds hr).1
    have hx : TwoBoxNumeratorCaps.topCap s 0<4 := hb.2.1
    rw [he] at hx
    linarith
  · have hacross:=(TwoBoxNumeratorCaps.acrossCorner_bounds
      (s:=s-3) ⟨by linarith [hr.1],by linarith [hr.2]⟩).2
    have hy : |TwoBoxNumeratorCaps.topCap s 1|<7 := hb.2.2
    rw [he] at hy
    linarith [(abs_lt.mp hy).2]
  · have hleft:=(TwoBoxNumeratorCaps.leftCorner_bounds
      (s:=s-7) ⟨by linarith [hr.1],by linarith [hr.2]⟩).1
    have hx : -(57/20:ℝ)<TwoBoxNumeratorCaps.topCap s 0 := hb.1
    rw [he] at hx
    linarith
private theorem bottomCap_not_rawPhysicalDomain {s : ℝ} (hs : s∈Icc (0:ℝ) 10) :
    TwoBoxProjection.project (TwoBoxNumeratorCaps.bottomCap s)∉rawPhysicalDomain := by
  intro h
  have hb:=rawPhysicalDomain_bounds h
  have hs':10-s∈Icc (0:ℝ) 10:=⟨by linarith [hs.2],by linarith [hs.1]⟩
  rcases TwoBoxNumeratorCaps.topCap_cases hs' with ⟨hr,he⟩ | ⟨hr,he⟩ | ⟨hr,he⟩
  · have hright:=(TwoBoxNumeratorCaps.rightCorner_bounds hr).1
    have hx : TwoBoxNumeratorCaps.topCap (10-s) 0<4 := hb.2.1
    rw [he] at hx
    linarith
  · have hacross:=(TwoBoxNumeratorCaps.acrossCorner_bounds
      (s:=10-s-3) ⟨by linarith [hr.1],by linarith [hr.2]⟩).2
    have hy : |-TwoBoxNumeratorCaps.topCap (10-s) 1|<7 := hb.2.2
    rw [abs_neg,he] at hy
    linarith [(abs_lt.mp hy).2]
  · have hleft:=(TwoBoxNumeratorCaps.leftCorner_bounds
      (s:=10-s-7) ⟨by linarith [hr.1],by linarith [hr.2]⟩).1
    have hx : -(57/20:ℝ)<TwoBoxNumeratorCaps.topCap (10-s) 0 := hb.1
    rw [he] at hx
    linarith
-- Concrete CLOSED foreign boxes and caps; no source endpoint is discarded.
private theorem rawPhysicalDomain_right_gate {x : Plane} (hx : Uout≤xi x-b) : x∉rawPhysicalDomain := by
  rintro ⟨y,hy,he⟩
  have hgate : Uout≤y 0 := by rw [←he,xi_P] at hx; linarith
  have hpos : 0<y 0 := lt_of_lt_of_le (q_five_pos.trans q_five_lt_Uout) hgate
  have hlt:=(radialTarget_positive hy hpos).trans (B_global_lt_Uout _)
  linarith
private theorem sigma_abs (y : ℝ) : sigma |y|=sigma y := by
  by_cases hy : 0≤y
  · rw [abs_of_nonneg hy]
  · rw [abs_of_neg (lt_of_not_ge hy),sigma_reflect]
private theorem xTeven_central_gate {y : ℝ} (hy : |y|≤1/8) : 3+c0≤xTeven y := by
  have he : xTeven y=xTpos |y| := by
    by_cases hp : 0≤y
    · rw [abs_of_nonneg hp,xTeven_eq_pos hp]
    · rw [abs_of_neg (lt_of_not_ge hp),←xTeven_reflect y]
      exact xTeven_eq_pos (neg_nonneg.mpr (lt_of_not_ge hp).le)
  rw [he]
  have h:=xTpos_strictAntiOn.antitoneOn ⟨abs_nonneg y,by linarith⟩ (by norm_num) hy
  have hquarter : xTpos (1/8:ℝ)=3+c0 := by norm_num [xTpos,c0]
  rwa [hquarter] at h
private theorem xMeven_outer_gate {y : ℝ} (hy : 3/8≤|y|) : 3+c0≤xMeven y := by
  have he : xMeven y=xMpos |y| := by
    by_cases hp : 0≤y
    · rw [abs_of_nonneg hp,xMeven_eq_pos hp]
    · rw [abs_of_neg (lt_of_not_ge hp),←xMeven_reflect y]
      exact xMeven_eq_pos (neg_nonneg.mpr (lt_of_not_ge hp).le)
  rw [he]
  by_cases hhalf : |y|≤1/2
  · have h:=xMpos_strictMonoOn.monotoneOn (by norm_num) ⟨by linarith,hhalf⟩ hy
    rwa [xMpos_three_eighths] at h
  · have hfull : tau (2*|y|)=1 := tau_one_of_one_le (by linarith [lt_of_not_ge hhalf])
    have hx : xMpos |y|=4 := by norm_num [xMpos,hfull,Real.cos_pi]
    rw [hx]
    linarith [c0_lt_one]
private theorem physical_vector_right_gate {x y : ℝ} (hx : 3+c0≤x) (hy : |y|≤1) :
    ![x,y]∉rawPhysicalDomain := by
  apply rawPhysicalDomain_right_gate
  have hσ : sigma y≤sigma 1 := by
    rw [←sigma_abs y]
    exact sigma_strictMonoOn.monotoneOn (abs_nonneg y) (by norm_num) hy
  have he:=mul_le_mul_of_nonneg_left hσ e_pos.le
  change Uout≤x-e*sigma y-b
  unfold Uout b
  linarith
private theorem p_K_x_coordinate {t : ℝ} (ht : t∈Icc (0:ℝ) 1) : p t 0=-4+2*t := by
  rw [p_K ht]
  change (2*t-1)-3=-4+2*t
  ring
private theorem p_Kback_x_coordinate {t : ℝ} (ht : t∈Icc (6:ℝ) 7) : p t 0=10-2*t := by
  rw [p_Kback ht]
  change (2*(7-t)-1)-3=10-2*t
  ring
private theorem p_K_foreign {t : ℝ} (ht : t∈Icc (0:ℝ) (9/16)) : p t∉rawPhysicalDomain := by
  intro h
  have hb:=(rawPhysicalDomain_bounds h).1
  rw [p_K_x_coordinate ⟨ht.1,by linarith [ht.2]⟩] at hb
  linarith [ht.2]
private theorem p_Kback_foreign {t : ℝ} (ht : t∈Icc (103/16:ℝ) 7) : p t∉rawPhysicalDomain := by
  intro h
  have hb:=(rawPhysicalDomain_bounds h).1
  rw [p_Kback_x_coordinate ⟨by linarith [ht.1],ht.2⟩] at hb
  linarith [ht.1]
private theorem p_Lupper_foreign {t : ℝ} (ht : t∈Icc (55/16:ℝ) (57/16)) : p t∉rawPhysicalDomain := by
  have hy : |7-2*t|≤1/8 := abs_le.mpr ⟨by linarith [ht.2],by linarith [ht.1]⟩
  rw [p_Lupper_even ⟨by linarith [ht.1],by linarith [ht.2]⟩]
  exact physical_vector_right_gate (xTeven_central_gate hy) (hy.trans (by norm_num))
private theorem p_Llower_foreign {t : ℝ} (ht : t∈Icc (17:ℝ) 18)
    (hout : t≤277/16 ∨ 283/16≤t) : p t∉rawPhysicalDomain := by
  have hy : |2*t-35|≤1 := abs_le.mpr ⟨by linarith [ht.1],by linarith [ht.2]⟩
  have hylo : 3/8≤|2*t-35| := by
    rcases hout with hl | hr
    · linarith [neg_le_abs (2*t-35)]
    · linarith [le_abs_self (2*t-35)]
  rw [p_Llower_even ht]
  exact physical_vector_right_gate (xMeven_outer_gate hylo) hy
private theorem p_bottomCap {t : ℝ} (ht : t∈Icc (7:ℝ) 17) :
    p t=TwoBoxProjection.project (TwoBoxNumeratorCaps.bottomCap (t-7)) := by
  have hh:=p_piece (5:Fin 8) (s:=t-7)
    (by norm_num [TwoBoxClosedCurve.arcLength,TwoBoxClosedCurve.pairIndex,
      TwoBoxClosedCurve.connectionLength]; constructor <;> linarith [ht.1,ht.2])
  simpa [TwoBoxClosedCurve.arcOffset,TwoBoxClosedCurve.prescribedArc,
    TwoBoxClosedCurve.pairIndex,TwoBoxClosedCurve.actualConnection] using hh
private theorem p_topCap {t : ℝ} (ht : t∈Icc (18:ℝ) 28) :
    p t=TwoBoxProjection.project (TwoBoxNumeratorCaps.topCap (t-18)) := by
  have hh:=p_piece (7:Fin 8) (s:=t-18)
    (by norm_num [TwoBoxClosedCurve.arcLength,TwoBoxClosedCurve.pairIndex,
      TwoBoxClosedCurve.connectionLength]; constructor <;> linarith [ht.1,ht.2])
  simpa [TwoBoxClosedCurve.arcOffset,TwoBoxClosedCurve.prescribedArc,
    TwoBoxClosedCurve.pairIndex,TwoBoxClosedCurve.actualConnection] using hh
private theorem p_bottomCap_foreign {t : ℝ} (ht : t∈Icc (7:ℝ) 17) : p t∉rawPhysicalDomain := by
  rw [p_bottomCap ht]
  exact bottomCap_not_rawPhysicalDomain ⟨by linarith [ht.1],by linarith [ht.2]⟩
private theorem p_topCap_foreign {t : ℝ} (ht : t∈Icc (18:ℝ) 28) : p t∉rawPhysicalDomain := by
  rw [p_topCap ht]
  exact topCap_not_rawPhysicalDomain ⟨by linarith [ht.1],by linarith [ht.2]⟩
-- Actual target membership of the three open source charts and full Circle coverage.
private theorem sourceClock_interval_chart (i : Fin 3) {t : ℝ}
    (ht : t∈Ioo (sourceClockLower i) (sourceClockUpper i)) :
    Circle.exp (2*Real.pi/28*t)∈(arc i).chart.target := by
  let s:=(sourceClockDiffeomorph i).symm t
  have hclock : sourceClock i s=t := by
    rw [←sourceClockDiffeomorph_apply]
    exact (sourceClockDiffeomorph i).apply_symm_apply t
  have hlo : -10<s := by
    apply (sourceClock_strictMono i).lt_iff_lt.mp
    rw [sourceClock_lower,hclock]
    exact ht.1
  have hhi : s<10 := by
    apply (sourceClock_strictMono i).lt_iff_lt.mp
    rw [sourceClock_upper,hclock]
    exact ht.2
  have hs : s∈(arc i).chart.source := (arc i).source_eq ▸ ⟨hlo,hhi⟩
  have htarget:=(arc i).chart.map_source hs
  rwa [arc_apply,hclock] at htarget
private theorem p_clock_covered {t : ℝ} (ht : t∈Icc (0:ℝ) 28) (hp : p t∈rawPhysicalDomain) :
    ∃ i : Fin 3,Circle.exp (2*Real.pi/28*t)∈(arc i).chart.target := by
  by_cases hT : t∈Ioo (9/16:ℝ) (55/16)
  · exact ⟨0,sourceClock_interval_chart 0 (by simpa [sourceClockLower,sourceClockUpper] using hT)⟩
  by_cases hB : t∈Ioo (57/16:ℝ) (103/16)
  · exact ⟨1,sourceClock_interval_chart 1 (by simpa [sourceClockLower,sourceClockUpper] using hB)⟩
  by_cases hM : t∈Ioo (277/16:ℝ) (283/16)
  · exact ⟨2,sourceClock_interval_chart 2 (by simpa [sourceClockLower,sourceClockUpper] using hM)⟩
  by_cases hleft : t≤9/16
  · exact False.elim (p_K_foreign ⟨ht.1,hleft⟩ hp)
  have hTupper : 55/16≤t := by
    by_contra h
    exact hT ⟨lt_of_not_ge hleft,lt_of_not_ge h⟩
  by_cases hrightT : t≤57/16
  · exact False.elim (p_Lupper_foreign ⟨hTupper,hrightT⟩ hp)
  have hBupper : 103/16≤t := by
    by_contra h
    exact hB ⟨lt_of_not_ge hrightT,lt_of_not_ge h⟩
  by_cases hleftB : t≤7
  · exact False.elim (p_Kback_foreign ⟨hBupper,hleftB⟩ hp)
  by_cases hbottom : t≤17
  · exact False.elim (p_bottomCap_foreign ⟨(lt_of_not_ge hleftB).le,hbottom⟩ hp)
  by_cases hleftM : t≤277/16
  · exact False.elim (p_Llower_foreign ⟨(lt_of_not_ge hbottom).le,by linarith⟩ (Or.inl hleftM) hp)
  have hMupper : 283/16≤t := by
    by_contra h
    exact hM ⟨lt_of_not_ge hleftM,lt_of_not_ge h⟩
  by_cases hrightM : t≤18
  · exact False.elim (p_Llower_foreign ⟨by linarith,hrightM⟩ (Or.inr hMupper) hp)
  exact False.elim (p_topCap_foreign ⟨(lt_of_not_ge hrightM).le,ht.2⟩ hp)
private theorem raw_no_other_strands (z : Circle) (hz : diagram.curve z∈rawPlaneDiffeomorph '' modelDisk) :
    ∃ i : Fin 3,z∈(arc i).chart.target := by
  rw [rawPlaneDiffeomorph_modelDisk] at hz
  obtain ⟨i,s,hs,hzclock,_⟩:=TwoBoxProjection.circle_source_piece (decreasingWord 1) (decreasingWord 1) z
  have ht : TwoBoxClosedCurve.arcOffset i+s∈Icc (0:ℝ) 28 := by
    fin_cases i <;> norm_num [TwoBoxClosedCurve.arcOffset,TwoBoxClosedCurve.arcLength,
      TwoBoxClosedCurve.pairIndex,TwoBoxClosedCurve.connectionLength] at hs ⊢
    all_goals constructor <;> linarith [hs.1,hs.2]
  have hp : p (TwoBoxClosedCurve.arcOffset i+s)∈rawPhysicalDomain := by
    rw [p_curve,←hzclock]
    exact hz
  obtain ⟨j,hj⟩:=p_clock_covered ht hp
  exact ⟨j,hzclock ▸ hj⟩

-- Actual outer q interpolation; scalar onto-ness uses the actual affine tails.
private def qTime (t r : ℝ) : ℝ := (1-tau t)*r+tau t*q r
private theorem qTime_smooth : ContDiff ℝ ∞ (fun tx : ℝ×ℝ => qTime tx.1 tx.2) :=
  ((contDiff_const.sub (Real.smoothTransition.contDiff.comp contDiff_fst)).mul contDiff_snd).add
    ((Real.smoothTransition.contDiff.comp contDiff_fst).mul (q_smooth.comp contDiff_snd))
private theorem qTime_hasDerivAt (t r : ℝ) : HasDerivAt (qTime t) ((1-tau t)+tau t*qDensity r) r := by
  change HasDerivAt (fun s:ℝ=>(1-tau t)*s+tau t*q s) ((1-tau t)+tau t*qDensity r) r
  simpa only [id_eq,mul_one] using ((hasDerivAt_id r).const_mul (1-tau t)).fun_add
    ((q_hasDerivAt r).const_mul (tau t))
private theorem qTime_slope_pos (t r : ℝ) : 0<(1-tau t)+tau t*qDensity r := by
  have h0:=Real.smoothTransition.nonneg t
  have h1:=Real.smoothTransition.le_one t
  by_cases hz : tau t=0
  · rw [hz]; norm_num
  have hprod:=mul_pos (lt_of_le_of_ne h0 (Ne.symm hz)) (qDensity_pos r)
  linarith
private theorem qTime_strictMono (t : ℝ) : StrictMono (qTime t) :=
  strictMono_of_hasDerivAt_pos (qTime_hasDerivAt t) (qTime_slope_pos t)
private theorem q_actual_left_tail {r : ℝ} (hr : r≤-12) : q r=q (-12)+(r+12) := by
  simpa only [q,sub_neg_eq_add] using RegularArcClock.speedClock_left_tail
    qDensity qDensity_smooth.continuous 0 (-12) r hr (fun s hs => qDensity_one_left hs)
private theorem q_actual_right_tail {r : ℝ} (hr : 12≤r) : q r=q 12+(r-12) :=
  RegularArcClock.speedClock_right_tail qDensity qDensity_smooth.continuous 0 12 r hr (fun _s hs => qDensity_one_right hs)
private theorem qTime_left_tail (t : ℝ) {r : ℝ} (hr : r≤-12) : qTime t r=r+tau t*(q (-12)+12) := by
  rw [qTime,q_actual_left_tail hr]
  ring
private theorem qTime_right_tail (t : ℝ) {r : ℝ} (hr : 12≤r) : qTime t r=r+tau t*(q 12-12) := by
  rw [qTime,q_actual_right_tail hr]
  ring
private theorem tau_mul_abs_bound (t c : ℝ) : |tau t*c|≤|c| := by
  rw [abs_mul,abs_of_nonneg (Real.smoothTransition.nonneg t)]
  simpa only [one_mul] using mul_le_mul_of_nonneg_right (Real.smoothTransition.le_one t) (abs_nonneg c)
private theorem qTime_surjective (t : ℝ) : Surjective (qTime t) := by
  intro y
  let a:=min y (-12)-|q (-12)+12|-1
  let d:=max y 12+|q 12-12|+1
  have ha : a≤-12 := by dsimp [a]; linarith [min_le_right y (-12:ℝ),abs_nonneg (q (-12)+12)]
  have hd : 12≤d := by dsimp [d]; linarith [le_max_right y (12:ℝ),abs_nonneg (q 12-12)]
  have hleft : qTime t a≤y := by
    rw [qTime_left_tail t ha]
    have h:=(abs_le.mp (tau_mul_abs_bound t (q (-12)+12))).2
    dsimp [a]
    linarith [min_le_left y (-12:ℝ)]
  have hright : y≤qTime t d := by
    rw [qTime_right_tail t hd]
    have h:=(abs_le.mp (tau_mul_abs_bound t (q 12-12))).1
    dsimp [d]
    linarith [le_max_left y (12:ℝ)]
  have had : a≤d := by linarith
  have hc : Continuous (qTime t) := qTime_smooth.continuous.comp (continuous_const.prodMk continuous_id)
  obtain ⟨r,_,hr⟩:=intermediate_value_Icc had hc.continuousOn ⟨hleft,hright⟩
  exact ⟨r,hr⟩
private theorem qTime_bijective (t : ℝ) : Bijective (qTime t) :=
  ⟨(qTime_strictMono t).injective,qTime_surjective t⟩
private def qTimeEquiv (t : ℝ) : ℝ ≃ ℝ := Equiv.ofBijective (qTime t) (qTime_bijective t)
private def qTimeInverse (t y : ℝ) : ℝ := (qTimeEquiv t).symm y
private theorem qTime_inverse (t y : ℝ) : qTime t (qTimeInverse t y)=y := (qTimeEquiv t).apply_symm_apply y
private theorem qTimeInverse_apply (t r : ℝ) : qTimeInverse t (qTime t r)=r := (qTimeEquiv t).symm_apply_apply r
private theorem qTimeInverse_smooth : ContDiff ℝ ∞ (fun p : ℝ×ℝ => qTimeInverse p.1 p.2) := by
  apply contDiff_iff_contDiffAt.mpr
  rintro ⟨t,y⟩
  let s:=qTimeInverse t y
  let f : ℝ×ℝ→ℝ:=fun p=>qTime (t+p.1) (s+p.2)-y
  have hf : ContDiff ℝ ∞ f :=
    (qTime_smooth.comp ((contDiff_const.add contDiff_fst).prodMk (contDiff_const.add contDiff_snd))).sub contDiff_const
  let c:=(1-tau t)+tau t*qDensity s
  have hc : 0<c:=qTime_slope_pos t s
  let A : ℝ ≃L[ℝ] ℝ:=ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 c hc.ne')
  have hA : ∀v,fderiv ℝ f (0,0) (0,v)=A v := by
    intro v
    have hp : HasDerivAt (fun z:ℝ=>((0:ℝ),z*v)) (0,v) 0 := by
      simpa using (hasDerivAt_const (0:ℝ) (0:ℝ)).prodMk ((hasDerivAt_id 0).mul_const v)
    have hd:=((hf.differentiable (by simp) (0,0)).hasFDerivAt).comp_hasDerivAt_of_eq 0 hp (by simp)
    have hline : HasDerivAt (fun z:ℝ=>f (0,z*v)) (c*v) 0 := by
      convert ((qTime_hasDerivAt t s).comp_of_eq 0
        (((hasDerivAt_id 0).mul_const v).const_add s) (by simp)).sub_const y using 1 <;> simp [f,c]
    have he:=hd.unique hline
    simpa [A,ContinuousLinearEquiv.unitsEquivAut_apply,mul_comm] using he
  obtain ⟨e,he,he0,_,hei⟩:=TripleNormalForms.exists_parameter_preserving_chart hf A hA
  have hf0 : f (0,0)=0 := by simp [f,s,qTime_inverse]
  have heval : e (0,0)=(0,0) := by rw [he,hf0]
  have het0 : (0,0)∈e.target := heval ▸ e.map_source he0
  let shift : ℝ×ℝ→ℝ×ℝ:=fun p=>(p.1-t,p.2-y)
  have hshift : ContDiff ℝ ∞ shift := (contDiff_fst.sub contDiff_const).prodMk (contDiff_snd.sub contDiff_const)
  have hshift0 : shift (t,y)=(0,0) := by simp [shift]
  have hlocal : ContDiffAt ℝ ∞ (fun p:ℝ×ℝ=>s+(e.symm (shift p)).2) (t,y) := by
    have hi:=hei.contDiffAt (e.open_target.mem_nhds het0)
    have hi' : ContDiffAt ℝ ∞ e.symm (shift (t,y)) := by rw [hshift0]; exact hi
    have hcomp:=hi'.comp (t,y) (hshift.contDiffAt (x:=(t,y)))
    exact contDiffAt_const.add (contDiffAt_snd.comp (t,y) hcomp)
  apply hlocal.congr_of_eventuallyEq
  have hneigh : ∀ᶠ p in 𝓝 (t,y),shift p∈e.target :=
    hshift.continuous.continuousAt.preimage_mem_nhds (by rw [hshift0]; exact e.open_target.mem_nhds het0)
  filter_upwards [hneigh] with p hp
  have hinv:=e.right_inv hp
  rw [he] at hinv
  have ht : (e.symm (shift p)).1=(shift p).1 := by simpa only using congrArg (fun z:ℝ×ℝ=>z.1) hinv
  have hx : f (e.symm (shift p))=(shift p).2:=congrArg (fun z:ℝ×ℝ=>z.2) hinv
  have hsol : qTime p.1 (s+(e.symm (shift p)).2)=p.2 := by
    change qTime (t+(e.symm (shift p)).1) (s+(e.symm (shift p)).2)-y=p.2-y at hx
    rw [ht] at hx
    dsimp [shift] at hx
    have htadd : t+(p.1-t)=p.1:=by ring
    rw [htadd] at hx
    linarith
  apply (qTime_strictMono p.1).injective
  rw [qTime_inverse]
  exact hsol.symm
private def qTimeDiffeomorph (t : ℝ) : ℝ ≃ₘ[ℝ] ℝ where
  toEquiv:=qTimeEquiv t
  contMDiff_toFun:=(qTime_smooth.comp (contDiff_const.prodMk contDiff_id)).contMDiff
  contMDiff_invFun:=(qTimeInverse_smooth.comp (contDiff_const.prodMk contDiff_id)).contMDiff
private theorem qTime_zero (r : ℝ) : qTime 0 r=r := by simp [qTime,tau]
private theorem qTime_one (r : ℝ) : qTime 1 r=q r := by simp [qTime,tau]
private theorem qTimeInverse_zero (y : ℝ) : qTimeInverse 0 y=y := by
  have h:=qTime_inverse 0 y
  rwa [qTime_zero] at h
private theorem qTimeInverse_one (y : ℝ) : qTimeInverse 1 y=qInverse y := by
  apply q_strictMono.injective
  rw [q_qInverse]
  have h:=qTime_inverse 1 y
  rwa [qTime_one] at h
-- Actual positive matrix deformation and actual positive triangular P deformation.
private def outerMatrixDen (t : ℝ) : ℝ := 1+(tau t)^2
private theorem outerMatrixDen_pos (t : ℝ) : 0<outerMatrixDen t := by
  unfold outerMatrixDen
  nlinarith [sq_nonneg (tau t)]
private def outerNq (t : ℝ) (x : Plane) : Plane :=
  ![qTime t (x 0)+tau t*qTime t (-x 1),tau t*qTime t (x 0)-qTime t (-x 1)]
private def outerNqInverse (t : ℝ) (x : Plane) : Plane :=
  ![qTimeInverse t ((x 0+tau t*x 1)/outerMatrixDen t),
    -qTimeInverse t ((tau t*x 0-x 1)/outerMatrixDen t)]
private theorem outerNq_joint : ContDiff ℝ ∞ (fun tx : ℝ×Plane => outerNq tx.1 tx.2) := by
  have hA : ContDiff ℝ ∞ (fun tx:ℝ×Plane=>qTime tx.1 (tx.2 0)) :=
    qTime_smooth.comp (contDiff_fst.prodMk ((contDiff_apply ℝ ℝ 0).comp contDiff_snd))
  have hD : ContDiff ℝ ∞ (fun tx:ℝ×Plane=>qTime tx.1 (-tx.2 1)) :=
    qTime_smooth.comp (contDiff_fst.prodMk (((contDiff_apply ℝ ℝ 1).comp contDiff_snd).neg))
  have hT : ContDiff ℝ ∞ (fun tx:ℝ×Plane=>tau tx.1) := Real.smoothTransition.contDiff.comp contDiff_fst
  apply contDiff_pi.mpr
  intro i
  fin_cases i
  · exact hA.add (hT.mul hD)
  · exact (hT.mul hA).sub hD
private theorem outerNqInverse_joint : ContDiff ℝ ∞ (fun tx : ℝ×Plane => outerNqInverse tx.1 tx.2) := by
  have hden : ContDiff ℝ ∞ (fun tx:ℝ×Plane=>outerMatrixDen tx.1) := by unfold outerMatrixDen tau; fun_prop
  have hA : ContDiff ℝ ∞ (fun tx:ℝ×Plane=>(tx.2 0+tau tx.1*tx.2 1)/outerMatrixDen tx.1) :=
    (((contDiff_apply ℝ ℝ 0).comp contDiff_snd).add
      ((Real.smoothTransition.contDiff.comp contDiff_fst).mul ((contDiff_apply ℝ ℝ 1).comp contDiff_snd))).div hden
        (fun tx=>(outerMatrixDen_pos tx.1).ne')
  have hB : ContDiff ℝ ∞ (fun tx:ℝ×Plane=>(tau tx.1*tx.2 0-tx.2 1)/outerMatrixDen tx.1) :=
    (((Real.smoothTransition.contDiff.comp contDiff_fst).mul ((contDiff_apply ℝ ℝ 0).comp contDiff_snd)).sub
      ((contDiff_apply ℝ ℝ 1).comp contDiff_snd)).div hden (fun tx=>(outerMatrixDen_pos tx.1).ne')
  apply contDiff_pi.mpr
  intro i
  fin_cases i
  · exact qTimeInverse_smooth.comp (contDiff_fst.prodMk hA)
  · exact (qTimeInverse_smooth.comp (contDiff_fst.prodMk hB)).neg
private theorem outerNqInverse_outerNq (t : ℝ) (x : Plane) : outerNqInverse t (outerNq t x)=x := by
  have hden:=(outerMatrixDen_pos t).ne'
  have hA : ((qTime t (x 0)+tau t*qTime t (-x 1))+tau t*(tau t*qTime t (x 0)-qTime t (-x 1)))/outerMatrixDen t=qTime t (x 0) := by
    field_simp [hden]
    unfold outerMatrixDen
    ring
  have hB : (tau t*(qTime t (x 0)+tau t*qTime t (-x 1))-(tau t*qTime t (x 0)-qTime t (-x 1)))/outerMatrixDen t=qTime t (-x 1) := by
    field_simp [hden]
    unfold outerMatrixDen
    ring
  ext i
  fin_cases i
  · change qTimeInverse t (((qTime t (x 0)+tau t*qTime t (-x 1))+tau t*(tau t*qTime t (x 0)-qTime t (-x 1)))/outerMatrixDen t)=x 0
    rw [hA,qTimeInverse_apply]
  · change -qTimeInverse t ((tau t*(qTime t (x 0)+tau t*qTime t (-x 1))-(tau t*qTime t (x 0)-qTime t (-x 1)))/outerMatrixDen t)=x 1
    rw [hB,qTimeInverse_apply,neg_neg]
private theorem outerNq_outerNqInverse (t : ℝ) (x : Plane) : outerNq t (outerNqInverse t x)=x := by
  have hden:=(outerMatrixDen_pos t).ne'
  ext i
  fin_cases i
  · change qTime t (qTimeInverse t ((x 0+tau t*x 1)/outerMatrixDen t))+
      tau t*qTime t (-(-qTimeInverse t ((tau t*x 0-x 1)/outerMatrixDen t)))=x 0
    rw [neg_neg,qTime_inverse,qTime_inverse]
    field_simp [hden]
    unfold outerMatrixDen
    ring
  · change tau t*qTime t (qTimeInverse t ((x 0+tau t*x 1)/outerMatrixDen t))-
      qTime t (-(-qTimeInverse t ((tau t*x 0-x 1)/outerMatrixDen t)))=x 1
    rw [neg_neg,qTime_inverse,qTime_inverse]
    field_simp [hden]
    unfold outerMatrixDen
    ring
private def outerNqDiffeomorph (t : ℝ) : Plane ≃ₘ⟮𝓘(ℝ,Plane),𝓘(ℝ,Plane)⟯ Plane where
  toFun:=outerNq t
  invFun:=outerNqInverse t
  left_inv:=outerNqInverse_outerNq t
  right_inv:=outerNq_outerNqInverse t
  contMDiff_toFun:=(outerNq_joint.comp (contDiff_const.prodMk contDiff_id)).contMDiff
  contMDiff_invFun:=(outerNqInverse_joint.comp (contDiff_const.prodMk contDiff_id)).contMDiff
private theorem outerNq_zero (x : Plane) : outerNq 0 x=x := by ext i; fin_cases i <;> simp [outerNq,tau,qTime_zero]
private theorem outerNq_one (x : Plane) : outerNq 1 x=Nq x := by ext i; fin_cases i <;> simp [outerNq,Nq,tau,qTime_one]
private def outerK (t ξ : ℝ) : ℝ := (1-tau t)+tau t*k ξ
private theorem outerK_pos (t ξ : ℝ) : 0<outerK t ξ := by
  have h0:=Real.smoothTransition.nonneg t
  have h1:=Real.smoothTransition.le_one t
  by_cases hz : tau t=0
  · simp [outerK,hz]
  have hp:=mul_pos (lt_of_le_of_ne h0 (Ne.symm hz)) (k_pos ξ)
  unfold outerK
  linarith
private theorem outerK_joint : ContDiff ℝ ∞ (fun tx:ℝ×ℝ=>outerK tx.1 tx.2) :=
  (contDiff_const.sub (Real.smoothTransition.contDiff.comp contDiff_fst)).add
    ((Real.smoothTransition.contDiff.comp contDiff_fst).mul (k_smooth.comp contDiff_snd))
private def outerXi (t : ℝ) (x : Plane) : ℝ := x 0-tau t*e*sigma (x 1)
private def outerP (t : ℝ) (x : Plane) : Plane :=
  ![tau t*b+x 0+tau t*e*sigma (outerK t (tau t*b+x 0)*x 1),outerK t (tau t*b+x 0)*x 1]
private def outerPInverse (t : ℝ) (x : Plane) : Plane :=
  ![outerXi t x-tau t*b,x 1/outerK t (outerXi t x)]
private theorem outerXi_joint : ContDiff ℝ ∞ (fun tx:ℝ×Plane=>outerXi tx.1 tx.2) :=
  ((contDiff_apply ℝ ℝ 0).comp contDiff_snd).sub
    (((Real.smoothTransition.contDiff.comp contDiff_fst).mul contDiff_const).mul
      (sigma_smooth.comp ((contDiff_apply ℝ ℝ 1).comp contDiff_snd)))
private theorem outerP_joint : ContDiff ℝ ∞ (fun tx:ℝ×Plane=>outerP tx.1 tx.2) := by
  have hT : ContDiff ℝ ∞ (fun tx:ℝ×Plane=>tau tx.1) := Real.smoothTransition.contDiff.comp contDiff_fst
  have hbase : ContDiff ℝ ∞ (fun tx:ℝ×Plane=>tau tx.1*b+tx.2 0) :=
    (hT.mul contDiff_const).add ((contDiff_apply ℝ ℝ 0).comp contDiff_snd)
  have hK : ContDiff ℝ ∞ (fun tx:ℝ×Plane=>outerK tx.1 (tau tx.1*b+tx.2 0)) :=
    outerK_joint.comp (contDiff_fst.prodMk hbase)
  have hV : ContDiff ℝ ∞ (fun tx:ℝ×Plane=>outerK tx.1 (tau tx.1*b+tx.2 0)*tx.2 1) :=
    hK.mul ((contDiff_apply ℝ ℝ 1).comp contDiff_snd)
  apply contDiff_pi.mpr
  intro i
  fin_cases i
  · exact hbase.add ((hT.mul contDiff_const).mul (sigma_smooth.comp hV))
  · exact hV
private theorem outerPInverse_joint : ContDiff ℝ ∞ (fun tx:ℝ×Plane=>outerPInverse tx.1 tx.2) := by
  have hK:ContDiff ℝ ∞ (fun tx:ℝ×Plane=>outerK tx.1 (outerXi tx.1 tx.2)) := outerK_joint.comp (contDiff_fst.prodMk outerXi_joint)
  apply contDiff_pi.mpr
  intro i
  fin_cases i
  · exact outerXi_joint.sub ((Real.smoothTransition.contDiff.comp contDiff_fst).mul contDiff_const)
  · exact ((contDiff_apply ℝ ℝ 1).comp contDiff_snd).div hK (fun tx=>(outerK_pos tx.1 _).ne')
private theorem outerXi_outerP (t : ℝ) (x : Plane) : outerXi t (outerP t x)=tau t*b+x 0 := by simp only [outerXi,outerP,Matrix.cons_val_zero,Matrix.cons_val_one]; ring
private theorem outerPInverse_outerP (t : ℝ) (x : Plane) : outerPInverse t (outerP t x)=x := by
  ext i
  fin_cases i
  · change outerXi t (outerP t x)-tau t*b=x 0
    rw [outerXi_outerP]
    ring
  · change outerK t (tau t*b+x 0)*x 1/outerK t (outerXi t (outerP t x))=x 1
    rw [outerXi_outerP]
    field_simp [(outerK_pos t _).ne']
private theorem outerP_outerPInverse (t : ℝ) (x : Plane) : outerP t (outerPInverse t x)=x := by
  have he : tau t*b+(outerXi t x-tau t*b)=outerXi t x := by ring
  have hv : outerK t (outerXi t x)*(x 1/outerK t (outerXi t x))=x 1 := by field_simp [(outerK_pos t _).ne']
  ext i
  fin_cases i
  · change tau t*b+(outerXi t x-tau t*b)+tau t*e*sigma (outerK t (tau t*b+(outerXi t x-tau t*b))*(x 1/outerK t (outerXi t x)))=x 0
    rw [he,hv]
    unfold outerXi
    ring
  · change outerK t (tau t*b+(outerXi t x-tau t*b))*(x 1/outerK t (outerXi t x))=x 1
    rw [he]
    exact hv
private def outerPDiffeomorph (t : ℝ) : Plane ≃ₘ⟮𝓘(ℝ,Plane),𝓘(ℝ,Plane)⟯ Plane where
  toFun:=outerP t
  invFun:=outerPInverse t
  left_inv:=outerPInverse_outerP t
  right_inv:=outerP_outerPInverse t
  contMDiff_toFun:=(outerP_joint.comp (contDiff_const.prodMk contDiff_id)).contMDiff
  contMDiff_invFun:=(outerPInverse_joint.comp (contDiff_const.prodMk contDiff_id)).contMDiff
private theorem outerP_zero (x : Plane) : outerP 0 x=x := by ext i; fin_cases i <;> simp [outerP,outerK,tau]
private theorem outerP_one (x : Plane) : outerP 1 x=P x := by ext i; fin_cases i <;> simp [outerP,outerK,P,tau]
-- Actual raw global Gamma and its actual global joint inverse.
private def outerGamma (t : ℝ) : Plane ≃ₘ⟮𝓘(ℝ,Plane),𝓘(ℝ,Plane)⟯ Plane :=
  ((outerNqDiffeomorph t).trans (radialFlow (tau t))).trans (outerPDiffeomorph t)
private theorem outerGamma_apply (t : ℝ) (x : Plane) :
    outerGamma t x=outerP t (radialFlow (tau t) (outerNq t x)) := rfl
private theorem outerGammaInverse_apply (t : ℝ) (x : Plane) :
    (outerGamma t).symm x=outerNqInverse t ((radialFlow (tau t)).symm (outerPInverse t x)) := rfl
private theorem outerGamma_joint : ContDiff ℝ ∞ (fun tx:ℝ×Plane=>outerGamma tx.1 tx.2) := by
  have hT : ContDiff ℝ ∞ (fun tx:ℝ×Plane=>tau tx.1) := Real.smoothTransition.contDiff.comp contDiff_fst
  have hR:=radialFlow_smooth.comp (hT.prodMk outerNq_joint)
  exact outerP_joint.comp (contDiff_fst.prodMk hR)
private theorem outerGammaInverse_joint : ContDiff ℝ ∞ (fun tx:ℝ×Plane=>(outerGamma tx.1).symm tx.2) := by
  have hT : ContDiff ℝ ∞ (fun tx:ℝ×Plane=>tau tx.1) := Real.smoothTransition.contDiff.comp contDiff_fst
  have hR:=radialFlowInverse_smooth.comp (hT.prodMk outerPInverse_joint)
  exact outerNqInverse_joint.comp (contDiff_fst.prodMk hR)
private theorem outerGamma_native : ContMDiff (𝓘(ℝ,ℝ).prod 𝓘(ℝ,Plane)) 𝓘(ℝ,Plane) ∞
    (fun tx:ℝ×Plane=>outerGamma tx.1 tx.2) := by
  have hp : ContMDiff (𝓘(ℝ,ℝ).prod 𝓘(ℝ,Plane)) 𝓘(ℝ,ℝ×Plane) ∞ (fun tx:ℝ×Plane=>(tx.1,tx.2)) :=
    (contMDiff_prod_module_iff _).mpr ⟨contMDiff_fst,contMDiff_snd⟩
  exact outerGamma_joint.comp_contMDiff hp
private theorem outerGammaInverse_native : ContMDiff (𝓘(ℝ,ℝ).prod 𝓘(ℝ,Plane)) 𝓘(ℝ,Plane) ∞
    (fun tx:ℝ×Plane=>(outerGamma tx.1).symm tx.2) := by
  have hp : ContMDiff (𝓘(ℝ,ℝ).prod 𝓘(ℝ,Plane)) 𝓘(ℝ,ℝ×Plane) ∞ (fun tx:ℝ×Plane=>(tx.1,tx.2)) :=
    (contMDiff_prod_module_iff _).mpr ⟨contMDiff_fst,contMDiff_snd⟩
  exact outerGammaInverse_joint.comp_contMDiff hp
private theorem outerGamma_zero (x : Plane) : outerGamma 0 x=x := by
  rw [outerGamma_apply,outerNq_zero]
  simp only [tau,Real.smoothTransition.zero_of_nonpos (le_refl (0:ℝ)),radialFlow_zero,outerP_zero]
private theorem outerGamma_one (x : Plane) : outerGamma 1 x=rawPlaneDiffeomorph x := by
  rw [outerGamma_apply,outerNq_one]
  simp only [tau,Real.smoothTransition.one_of_one_le (le_refl (1:ℝ)),outerP_one,rawPlaneDiffeomorph_apply]
private def outerWorldHomeomorph : (ℝ×Plane) ≃ₜ (ℝ×Plane) where
  toFun:=fun tx=>(tx.1,outerGamma tx.1 tx.2)
  invFun:=fun tx=>(tx.1,(outerGamma tx.1).symm tx.2)
  left_inv:=by rintro ⟨t,x⟩; exact Prod.ext rfl ((outerGamma t).symm_apply_apply x)
  right_inv:=by rintro ⟨t,x⟩; exact Prod.ext rfl ((outerGamma t).apply_symm_apply x)
  continuous_toFun:=continuous_fst.prodMk outerGamma_joint.continuous
  continuous_invFun:=continuous_fst.prodMk outerGammaInverse_joint.continuous
private def outerWorld : OpenPartialHomeomorph (ℝ×Plane) (ℝ×Plane) := outerWorldHomeomorph.toOpenPartialHomeomorph
private theorem outerWorld_source : outerWorld.source=univ := rfl
private theorem outerWorld_target : outerWorld.target=univ := rfl
private theorem outerWorld_smooth : ContDiffOn ℝ ∞ outerWorld outerWorld.source :=
  (contDiff_fst.prodMk outerGamma_joint).contDiffOn
private theorem outerWorldInverse_smooth : ContDiffOn ℝ ∞ outerWorld.symm outerWorld.target :=
  (contDiff_fst.prodMk outerGammaInverse_joint).contDiffOn
private theorem coordinateK16_compact : IsCompact coordinateK16 := by
  have hclosed : IsClosed coordinateK16 :=
    isClosed_le planeSquareNorm_smooth.continuous continuous_const
  have hsubset : coordinateK16⊆Metric.closedBall (0:Plane) 16 := by
    intro x hx
    change x 0^2+x 1^2≤(16:ℝ)^2 at hx
    rw [Metric.mem_closedBall,dist_zero_right]
    apply (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ)≤16)).mpr
    intro i
    fin_cases i <;> rw [Real.norm_eq_abs]
    · change |x 0|≤16
      nlinarith [sq_nonneg (x 1),sq_abs (x 0),abs_nonneg (x 0)]
    · change |x 1|≤16
      nlinarith [sq_nonneg (x 0),sq_abs (x 1),abs_nonneg (x 1)]
  exact (isCompact_closedBall (0:Plane) 16).of_isClosed_subset hclosed hsubset
private def outerTrack : Set (ℝ×Plane) := outerWorld '' (Icc (-2:ℝ) 2 ×ˢ coordinateK16)
private theorem outerTrack_compact : IsCompact outerTrack :=
  (isCompact_Icc.prod coordinateK16_compact).image outerWorldHomeomorph.continuous
private theorem outerTrack_mem {t : ℝ} (ht : t∈Icc (-2:ℝ) 2) {x : Plane} (hx : x∈coordinateK16) :
    (t,outerGamma t x)∈outerTrack := ⟨(t,x),⟨ht,hx⟩,rfl⟩
-- Existing local-velocity extension is applied to the actual whole K16 track,
-- never to a merely chosen small epsilon/r neighborhood.
private theorem outerExtension_exists : ∃ Z:ℝ×Plane→Plane,
    ContDiff ℝ ∞ Z ∧ HasCompactSupport Z ∧
    EqOn Z (LocalMotionExtension.localVelocity outerWorld) outerTrack := by
  obtain ⟨Z,hZ,hZc,_,hZeq⟩:=LocalMotionExtension.exists_compactlySupported_local_extension
    (U:=(univ:Set (ℝ×Plane))) isOpen_univ outerTrack_compact (subset_univ _)
    (LocalMotionExtension.localVelocity outerWorld)
    (by rw [←outerWorld_target]; exact LocalMotionExtension.localVelocity_contDiffOn outerWorld outerWorld_smooth outerWorldInverse_smooth)
  exact ⟨Z,hZ,hZc,hZeq⟩
private def outerExtension : ℝ×Plane→Plane:=outerExtension_exists.choose
private theorem outerExtension_smooth : ContDiff ℝ ∞ outerExtension:=outerExtension_exists.choose_spec.1
private theorem outerExtension_compact : HasCompactSupport outerExtension:=outerExtension_exists.choose_spec.2.1
private theorem outerExtension_eq : EqOn outerExtension (LocalMotionExtension.localVelocity outerWorld) outerTrack:=outerExtension_exists.choose_spec.2.2
private def outerTimeCutoff (t : ℝ) : ℝ:=tau (t+2)*tau (2-t)
private theorem outerTimeCutoff_smooth : ContDiff ℝ ∞ outerTimeCutoff:=by unfold outerTimeCutoff tau; fun_prop
private theorem outerTimeCutoff_one {t : ℝ} (ht:t∈Icc (0:ℝ) 1) : outerTimeCutoff t=1:=by
  rw [outerTimeCutoff,tau_one_of_one_le (by linarith [ht.1]),tau_one_of_one_le (by linarith [ht.2]),one_mul]
private theorem outerTimeCutoff_zero {t : ℝ} (ht:t≤-2 ∨ 2≤t) : outerTimeCutoff t=0:=by
  rcases ht with hl | hr
  · rw [outerTimeCutoff,tau_zero_of_nonpos (by linarith),zero_mul]
  · rw [outerTimeCutoff,tau_zero_of_nonpos (by linarith : 2-t≤0),mul_zero]
private def outerCompactField (tx:ℝ×Plane) : Plane:=outerTimeCutoff tx.1 • outerExtension tx
private theorem outerCompactField_smooth : ContDiff ℝ ∞ outerCompactField:=
  (outerTimeCutoff_smooth.comp contDiff_fst).smul outerExtension_smooth
private theorem outerCompactField_compact : HasCompactSupport outerCompactField:=by
  apply HasCompactSupport.of_support_subset_isCompact outerExtension_compact
  intro tx htx
  apply subset_tsupport
  intro hz
  exact htx (by simp [outerCompactField,hz])
private theorem outerCompactField_track {t : ℝ} (ht:t∈Icc (0:ℝ) 1) {x:Plane} (hx:x∈coordinateK16) :
    outerCompactField (t,outerGamma t x)=LocalMotionExtension.localVelocity outerWorld (outerWorld (t,x)):=by
  rw [outerCompactField,outerTimeCutoff_one ht,one_smul]
  exact outerExtension_eq (outerTrack_mem ⟨by linarith [ht.1],by linarith [ht.2]⟩ hx)
private theorem outerGamma_unit_ODE {x:Plane} (hx:x∈coordinateK16) (t:ℝ) (ht:t∈Icc (0:ℝ) 1) :
    HasDerivAt (fun a:ℝ=>outerGamma a x) (outerCompactField (t,outerGamma t x)) t:=by
  rw [outerCompactField_track ht hx]
  exact LocalMotionExtension.localVelocity_hasDerivAt outerWorld outerWorld_smooth (by rw [outerWorld_source]; exact mem_univ _)
@[irreducible] private def outerCompactFlow (t:ℝ) : Plane ≃ₘ⟮𝓘(ℝ,Plane),𝓘(ℝ,Plane)⟯ Plane:=
  ParametricLocalMotion.flowDiffeomorph outerCompactField outerCompactField_smooth outerCompactField_compact t
private theorem outerCompactFlow_apply (t:ℝ) (x:Plane) :
    outerCompactFlow t x=normedTimeDependentFlow outerCompactField outerCompactField_smooth outerCompactField_compact t x:=by
  unfold outerCompactFlow
  rfl
private theorem outerCompactFlow_symm_apply (t:ℝ) (x:Plane) :
    (outerCompactFlow t).symm x=normedTimeDependentInverse outerCompactField outerCompactField_smooth outerCompactField_compact t x:=by
  unfold outerCompactFlow
  rfl
private theorem outerCompactFlow_smooth : ContDiff ℝ ∞ (fun tx:ℝ×Plane=>outerCompactFlow tx.1 tx.2):=by
  unfold outerCompactFlow
  exact ParametricLocalMotion.flowDiffeomorph_contDiff outerCompactField outerCompactField_smooth outerCompactField_compact
private theorem outerCompactFlowInverse_smooth : ContDiff ℝ ∞ (fun tx:ℝ×Plane=>(outerCompactFlow tx.1).symm tx.2):=by
  unfold outerCompactFlow
  exact ParametricLocalMotion.flowDiffeomorph_inverse_contDiff outerCompactField outerCompactField_smooth outerCompactField_compact
private theorem outerCompactFlow_zero (x:Plane) : outerCompactFlow 0 x=x:=by
  rw [outerCompactFlow_apply]
  exact normedTimeDependentFlow_zero outerCompactField outerCompactField_smooth outerCompactField_compact x
private theorem outerCompactFlow_unit_eq {x:Plane} (hx:x∈coordinateK16) {t:ℝ} (ht:t∈Icc (0:ℝ) 1) :
    outerCompactFlow t x=outerGamma t x:=by
  have h:=LocalMotionExtension.normedFlow_eq_solution_Icc outerCompactField outerCompactField_smooth outerCompactField_compact
    (outerGamma_unit_ODE hx) t ht
  rw [outerGamma_zero] at h
  rw [outerCompactFlow_apply]
  exact h
private theorem outerCompactFlow_final_eq {x:Plane} (hx:x∈coordinateK16) : outerCompactFlow 1 x=rawPlaneDiffeomorph x:=
  (outerCompactFlow_unit_eq hx (by norm_num)).trans (outerGamma_one x)
private def outerScheduledFlow (t:ℝ) : Plane ≃ₘ⟮𝓘(ℝ,Plane),𝓘(ℝ,Plane)⟯ Plane:=outerCompactFlow (tau t)
private theorem outerScheduledFlow_smooth : ContDiff ℝ ∞ (fun tx:ℝ×Plane=>outerScheduledFlow tx.1 tx.2):=by
  have hT:ContDiff ℝ ∞ (fun tx:ℝ×Plane=>tau tx.1):=Real.smoothTransition.contDiff.comp contDiff_fst
  have hp:ContDiff ℝ ∞ (fun tx:ℝ×Plane=>(tau tx.1,tx.2)):=hT.prodMk contDiff_snd
  change ContDiff ℝ ∞ (fun tx:ℝ×Plane=>outerCompactFlow (tau tx.1) tx.2)
  exact outerCompactFlow_smooth.comp hp
private theorem outerScheduledFlowInverse_smooth : ContDiff ℝ ∞ (fun tx:ℝ×Plane=>(outerScheduledFlow tx.1).symm tx.2):=by
  have hT:ContDiff ℝ ∞ (fun tx:ℝ×Plane=>tau tx.1):=Real.smoothTransition.contDiff.comp contDiff_fst
  have hp:ContDiff ℝ ∞ (fun tx:ℝ×Plane=>(tau tx.1,tx.2)):=hT.prodMk contDiff_snd
  change ContDiff ℝ ∞ (fun tx:ℝ×Plane=>(outerCompactFlow (tau tx.1)).symm tx.2)
  exact outerCompactFlowInverse_smooth.comp hp
private theorem outerScheduledFlow_nonpos (x:Plane) {t:ℝ} (ht:t≤0) : outerScheduledFlow t x=x:=by
  rw [outerScheduledFlow,tau_zero_of_nonpos ht,outerCompactFlow_zero]
private theorem outerScheduledFlow_one_le (x:Plane) {t:ℝ} (ht:1≤t) : outerScheduledFlow t x=outerCompactFlow 1 x:=by
  rw [outerScheduledFlow,tau_one_of_one_le ht]
private theorem outerScheduledFlow_K16 (t:ℝ) {x:Plane} (hx:x∈coordinateK16) :
    outerScheduledFlow t x=outerGamma (tau t) x:=
  outerCompactFlow_unit_eq hx ⟨Real.smoothTransition.nonneg t,Real.smoothTransition.le_one t⟩
private def outerSupport : Set Plane:=normedTimeFlowSupport outerCompactField
private theorem outerSupport_compact : IsCompact outerSupport:=normedTimeFlowSupport_isCompact outerCompactField outerCompactField_compact
private theorem outerScheduledFlow_fixed {x:Plane} (hx:x∉outerSupport) (t:ℝ) : outerScheduledFlow t x=x:=by
  rw [outerScheduledFlow,outerCompactFlow_apply]
  exact normedTimeDependentFlow_eq_self outerCompactField outerCompactField_smooth outerCompactField_compact hx (tau t)
private def outerActualMotion : TauCeti.Diffeotopy 𝓘(ℝ,Plane) ∞ Plane:=by
  have hc:ContMDiff ((𝓡∂ 1).prod 𝓘(ℝ,Plane)) 𝓘(ℝ,ℝ) ∞ (fun p:unitInterval×Plane=>(p.1:ℝ)):=
    contMDiff_subtypeVal_Icc.comp contMDiff_fst
  have htau:ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) ∞ tau:=Real.smoothTransition.contDiff.contMDiff
  have hs:ContMDiff ((𝓡∂ 1).prod 𝓘(ℝ,Plane)) 𝓘(ℝ,ℝ) ∞ (fun p:unitInterval×Plane=>tau (p.1:ℝ)):=
    htau.comp hc
  have hp:ContMDiff ((𝓡∂ 1).prod 𝓘(ℝ,Plane)) 𝓘(ℝ,ℝ×Plane) ∞ (fun p:unitInterval×Plane=>(tau (p.1:ℝ),p.2)):=
    (contMDiff_prod_module_iff _).mpr ⟨hs,contMDiff_snd⟩
  refine {
    toDiffeomorph:={
      toEquiv:={
        toFun:=fun p=>(p.1,outerCompactFlow (tau (p.1:ℝ)) p.2)
        invFun:=fun p=>(p.1,(outerCompactFlow (tau (p.1:ℝ))).symm p.2)
        left_inv:=fun p=>Prod.ext rfl ((outerCompactFlow (tau (p.1:ℝ))).symm_apply_apply p.2)
        right_inv:=fun p=>Prod.ext rfl ((outerCompactFlow (tau (p.1:ℝ))).apply_symm_apply p.2)}
      contMDiff_toFun:=contMDiff_fst.prodMk (outerCompactFlow_smooth.comp_contMDiff hp)
      contMDiff_invFun:=contMDiff_fst.prodMk (outerCompactFlowInverse_smooth.comp_contMDiff hp)}
    fst_apply:=fun _=>rfl
    snd_apply_zero':=?_}
  intro x
  change outerScheduledFlow 0 x=x
  exact outerScheduledFlow_nonpos x (by norm_num)
private theorem outerActualMotion_final (x:Plane) : outerActualMotion.final x=outerCompactFlow 1 x:=by
  change outerScheduledFlow 1 x=outerCompactFlow 1 x
  exact outerScheduledFlow_one_le x (by norm_num)
private theorem outerActualMotion_fixed (t:unitInterval) {x:Plane} (hx:x∉outerSupport) : outerActualMotion (t,x)=x:=
  outerScheduledFlow_fixed hx (t:ℝ)

-- The public plane is literally the endpoint of the actual compact native motion.
private theorem prefixMotion_apply (t:unitInterval) (x:Plane) : prefixMotion (t,x)=prefixFlow (t:ℝ) x:=by
  unfold prefixMotion prefixFlow
  simpa only [mul_one] using ParametricLocalMotion.scaledFlowDiffeotopy_apply
    prefixField prefixField_smooth prefixField_compact 1 t x
/-- Actual pointwise composition of the proved BEFORE prefix and actual K16 compactification. -/
def compactMotion : TauCeti.Diffeotopy 𝓘(ℝ,Plane) ∞ Plane:=prefixMotion.trans outerActualMotion
/-- Genuine native global diffeomorphism, defined by the actual compact motion endpoint. -/
def plane : Plane ≃ₘ⟮𝓘(ℝ,Plane),𝓘(ℝ,Plane)⟯ Plane:=compactMotion.final
/-- Actual compact spatial support, with no desired geometry supplied as an input. -/
def support : Set Plane:=prefixSpace∪outerSupport
theorem support_compact : IsCompact support:=prefixSpace_compact.union outerSupport_compact
private theorem compactMotion_apply (t:unitInterval) (x:Plane) :
    compactMotion (t,x)=outerScheduledFlow (t:ℝ) (prefixFlow (t:ℝ) x):=by
  rw [compactMotion,TauCeti.Diffeotopy.trans_apply,prefixMotion_apply]
  rfl
theorem compactMotion_fixed (t:unitInterval) (x:Plane) (hx:x∉support) : compactMotion (t,x)=x:=by
  have hprefix : x∉prefixSpace:=fun h=>hx (Or.inl h)
  have houter : x∉outerSupport:=fun h=>hx (Or.inr h)
  rw [compactMotion_apply,prefixFlow_fixed hprefix]
  exact outerScheduledFlow_fixed houter (t:ℝ)
theorem compactMotion_final (x:Plane) : compactMotion.final x=plane x:=rfl
private theorem plane_apply (x:Plane) : plane x=outerCompactFlow 1 (prefixFlow 1 x):=by
  rw [plane,compactMotion,TauCeti.Diffeotopy.final_trans]
  change outerActualMotion.final (prefixMotion.final x)=outerCompactFlow 1 (prefixFlow 1 x)
  rw [prefixMotion_final,outerActualMotion_final]
private theorem plane_eq_raw_K16 {x:Plane} (hx:x∈coordinateK16) :
    plane x=rawPlaneDiffeomorph (prefixFlow 1 x):=by
  rw [plane_apply]
  apply outerCompactFlow_final_eq
  rw [←prefixFlow_K16 1]
  exact ⟨x,hx,rfl⟩
private theorem explicitBefore_K16 (i:Fin 3) {s:ℝ} (hs:s∈Icc (-10:ℝ) 10) :
    explicitBefore i s∈coordinateK16:=by
  have hab : |s|≤10:=abs_le.mpr hs
  have hcut0:=explicitCutoff_nonneg s
  have hcut1:=explicitCutoff_le_one s
  have hdiag : |s-explicitCutoff s/4|≤41/4:=abs_le.mpr ⟨by linarith [hs.1],by linarith [hs.2]⟩
  fin_cases i <;> norm_num [explicitBefore,coordinateK16]
  all_goals nlinarith [sq_abs s,sq_abs (s-explicitCutoff s/4),abs_nonneg s,abs_nonneg (s-explicitCutoff s/4)]
private theorem diagram_arc (i:Fin 3) (s:ℝ) : diagram.curve ((arc i).chart s)=p (sourceClock i s):=by
  rw [arc_apply,←p_curve]
private theorem rawPlane_explicitBefore (i:Fin 3) {s:ℝ} (hs:s∈Icc (-10:ℝ) 10) :
    rawPlaneDiffeomorph (explicitBefore i s)=diagram.curve ((arc i).chart s):=by
  rw [diagram_arc]
  fin_cases i
  · simpa [explicitBefore,sourceClock,T] using rawPlane_horizontal hs
  · simpa [explicitBefore,sourceClock,Btm] using rawPlane_vertical hs
  · simpa [explicitBefore,sourceClock,M] using rawPlane_middle hs
theorem plane_template (i:Fin 3) (s:ℝ) (hs:s∈Ioo (-10:ℝ) 10) :
    plane (riiiTemplate beforeTime i s)=diagram.curve ((arc i).chart s):=by
  rw [plane_apply,prefix_before,outerCompactFlow_final_eq (explicitBefore_K16 i ⟨hs.1.le,hs.2.le⟩)]
  exact rawPlane_explicitBefore i ⟨hs.1.le,hs.2.le⟩
private theorem modelDisk_K16 : modelDisk⊆coordinateK16:=by
  intro x hx
  change x 0^2+x 1^2<25 at hx
  change x 0^2+x 1^2≤(16:ℝ)^2
  linarith
private theorem plane_modelDisk : plane '' modelDisk=rawPlaneDiffeomorph '' modelDisk:=by
  apply Set.Subset.antisymm
  · rintro y ⟨x,hx,rfl⟩
    have hpre : prefixFlow 1 x∈modelDisk:=by
      rw [←prefixFlow_modelDisk 1]
      exact ⟨x,hx,rfl⟩
    refine ⟨prefixFlow 1 x,hpre,?_⟩
    exact (plane_eq_raw_K16 (modelDisk_K16 hx)).symm
  · rintro y ⟨x,hx,rfl⟩
    have hpre : x∈prefixFlow 1 '' modelDisk:=by rw [prefixFlow_modelDisk]; exact hx
    obtain ⟨a,ha,he⟩:=hpre
    refine ⟨a,ha,?_⟩
    rw [plane_eq_raw_K16 (modelDisk_K16 ha),he]
theorem no_other_strands (z:Circle) (hz:diagram.curve z∈plane '' modelDisk) :
    ∃ i:Fin 3,z∈(arc i).chart.target:=by
  rw [plane_modelDisk] at hz
  exact raw_no_other_strands z hz
-- Actual invertible differential and time continuity, from the genuine native motion.
private def motionSlice (t:ℝ) : Plane ≃ₘ⟮𝓘(ℝ,Plane),𝓘(ℝ,Plane)⟯ Plane:=
  (prefixFlow t).trans (outerScheduledFlow t)
private theorem motionSlice_smooth : ContDiff ℝ ∞ (fun tx:ℝ×Plane=>motionSlice tx.1 tx.2):=
  outerScheduledFlow_smooth.comp (contDiff_fst.prodMk prefixFlow_smooth)
private theorem motionSliceInverse_smooth : ContDiff ℝ ∞ (fun tx:ℝ×Plane=>(motionSlice tx.1).symm tx.2):=
  prefixInverse_smooth.comp (contDiff_fst.prodMk outerScheduledFlowInverse_smooth)
private theorem motionSlice_zero (x:Plane) : motionSlice 0 x=x:=by
  change outerScheduledFlow 0 (prefixFlow 0 x)=x
  rw [prefixFlow_zero,outerScheduledFlow_nonpos x (by norm_num)]
private theorem motionSlice_one (x:Plane) : motionSlice 1 x=plane x:=by
  rw [plane_apply]
  change outerScheduledFlow 1 (prefixFlow 1 x)=outerCompactFlow 1 (prefixFlow 1 x)
  exact outerScheduledFlow_one_le _ (by norm_num)
private theorem motionSlice_compactMotion (t:unitInterval) (x:Plane) : motionSlice (t:ℝ) x=compactMotion (t,x):=
  (compactMotion_apply t x).symm
private theorem motionDifferential_injective (t:ℝ) (x:Plane) : Injective (fderiv ℝ (motionSlice t) x):=by
  have hf : ContDiff ℝ ∞ (motionSlice t):=(motionSlice t).contMDiff.contDiff
  have hg : ContDiff ℝ ∞ (motionSlice t).symm:=(motionSlice t).symm.contMDiff.contDiff
  have hd:=((hg.differentiable (by simp) (motionSlice t x)).hasFDerivAt).comp x
    ((hf.differentiable (by simp) x).hasFDerivAt)
  have heq : (motionSlice t).symm ∘ motionSlice t=id:=funext (motionSlice t).symm_apply_apply
  have hid : (fderiv ℝ (motionSlice t).symm (motionSlice t x)).comp (fderiv ℝ (motionSlice t) x)=ContinuousLinearMap.id ℝ Plane:=by
    simpa only [heq,fderiv_id] using hd.fderiv.symm
  intro u v huv
  have h:=congrArg (fderiv ℝ (motionSlice t).symm (motionSlice t x)) huv
  change ((fderiv ℝ (motionSlice t).symm (motionSlice t x)).comp (fderiv ℝ (motionSlice t) x)) u=
    ((fderiv ℝ (motionSlice t).symm (motionSlice t x)).comp (fderiv ℝ (motionSlice t) x)) v at h
  rw [hid] at h
  exact h
private def motionJacobian (t:ℝ) (x:Plane) : ℝ:=orderedDet (fderiv ℝ (motionSlice t) x)
private theorem motionDifferential_column (t:ℝ) (x:Plane) (i:Fin 2) :
    fderiv ℝ (motionSlice t) x (planeBasis i)=
    fderiv ℝ (fun tx:ℝ×Plane=>motionSlice tx.1 tx.2) (t,x) (0,planeBasis i):=by
  have h:=((motionSlice_smooth.differentiable (by simp) (t,x)).hasFDerivAt).comp x
    ((hasFDerivAt_const t x).prodMk (hasFDerivAt_id x))
  change fderiv ℝ ((fun tx:ℝ×Plane=>motionSlice tx.1 tx.2) ∘ Prod.mk t) x (planeBasis i)=
    fderiv ℝ (fun tx:ℝ×Plane=>motionSlice tx.1 tx.2) (t,x) (0,planeBasis i)
  rw [h.fderiv]
  rfl
private theorem motionJacobian_continuous (x:Plane) : Continuous (fun t:ℝ=>motionJacobian t x):=by
  have hdf:=(motionSlice_smooth.continuous_fderiv (by simp)).comp
    (continuous_id.prodMk (continuous_const : Continuous (fun _:ℝ=>x)))
  have hc0:=hdf.clm_apply (continuous_const : Continuous (fun _:ℝ=>((0:ℝ),planeBasis 0)))
  have hc1:=hdf.clm_apply (continuous_const : Continuous (fun _:ℝ=>((0:ℝ),planeBasis 1)))
  have heq : (fun t:ℝ=>motionJacobian t x)=(fun t:ℝ=>
      (fderiv ℝ (fun tx:ℝ×Plane=>motionSlice tx.1 tx.2) (t,x) (0,planeBasis 0) 0)*
      (fderiv ℝ (fun tx:ℝ×Plane=>motionSlice tx.1 tx.2) (t,x) (0,planeBasis 1) 1)-
      (fderiv ℝ (fun tx:ℝ×Plane=>motionSlice tx.1 tx.2) (t,x) (0,planeBasis 1) 0)*
      (fderiv ℝ (fun tx:ℝ×Plane=>motionSlice tx.1 tx.2) (t,x) (0,planeBasis 0) 1)):=by
    funext t
    unfold motionJacobian orderedDet
    rw [motionDifferential_column,motionDifferential_column]
  rw [heq]
  exact (((continuous_apply 0).comp hc0).mul ((continuous_apply 1).comp hc1)).sub
    (((continuous_apply 0).comp hc1).mul ((continuous_apply 1).comp hc0))
private theorem motionJacobian_zero (x:Plane) : motionJacobian 0 x=1:=by
  have hf : (motionSlice 0 : Plane→Plane)=id:=funext motionSlice_zero
  unfold motionJacobian
  rw [hf,fderiv_id]
  norm_num [orderedDet,planeBasis]
private theorem motionJacobian_pos (t:ℝ) (x:Plane) : 0<motionJacobian t x:=
  continuous_nonzero_pos_of_zero_one (motionJacobian_continuous x)
    (fun s=>orderedDet_ne_zero_of_injective _ (motionDifferential_injective s x))
    (motionJacobian_zero x) t
/-- The determinant of the actual ordered coordinate columns of the final map. -/
def jacobian (x:Plane) : ℝ:=orderedDet (fderiv ℝ plane x)
theorem jacobian_pos (x:Plane) : 0<jacobian x:=by
  have hf : (plane : Plane→Plane)=motionSlice 1:=by funext y; exact (motionSlice_one y).symm
  unfold jacobian
  rw [hf]
  exact motionJacobian_pos 1 x

end KnotHolonomy.Family.M1TrianglePlaneChart
