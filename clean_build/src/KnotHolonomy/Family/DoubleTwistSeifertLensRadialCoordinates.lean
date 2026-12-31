import KnotHolonomy.Family.DoubleTwistSeifertCircles
import KnotHolonomy.Geometry.CircleRadialDirectionDiffeomorph
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Actual small-lens radial coordinates

Quantitative calculus below uses the literal smoothTransition, frozen cosine
inverse and frozen caps. The circle direction/radius construction remains a
subsequent stage until its actual angular order and native inverse are proved.
No star, degree, disk, surface or genus certificate is an input.
-/

noncomputable section
open Set Function Filter Topology
open scoped Manifold ContDiff
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.Family.DoubleTwistSeifertLensRadialCoordinates
open SmoothTwistBox DoubleTwistLayout DoubleTwistCrossingIndex TwistCrossings
open KnotHolonomy.Unknotting.DiagramEquivalence
open DoubleTwistSeifertSourcePieces DoubleTwistSeifertSeams DoubleTwistSeifertCircles
open DoubleTwistSeifertPermutation DoubleTwistProjection
open KnotHolonomy.Geometry OrientedCrossingSmoothing OrientedSmoothingClockOrder

/-- Literal quotient-rule derivative of the actual transition. -/
def transitionSlope (x : ℝ) : ℝ :=
  expNegInvGlue x * expNegInvGlue (1 - x) * (x⁻¹ ^ 2 + (1 - x)⁻¹ ^ 2) /
    (expNegInvGlue x + expNegInvGlue (1 - x)) ^ 2

theorem transition_hasDerivAt (x : ℝ) :
    HasDerivAt Real.smoothTransition (transitionSlope x) x := by
  have hg (u : ℝ) : HasDerivAt expNegInvGlue (u⁻¹ ^ 2 * expNegInvGlue u) u := by
    simpa using expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul (1 : Polynomial ℝ) u
  have hb : HasDerivAt (fun u : ℝ => expNegInvGlue (1 - u))
      (-((1 - x)⁻¹ ^ 2 * expNegInvGlue (1 - x))) x := by
    convert (hg (1 - x)).comp x ((hasDerivAt_const x 1).sub (hasDerivAt_id x)) using 1
    · rfl
    · ring
  have hd := (hg x).div ((hg x).add hb) (Real.smoothTransition.pos_denom x).ne'
  convert hd using 1
  · rfl
  · dsimp [transitionSlope]
    ring

@[simp] theorem transition_deriv (x : ℝ) : deriv Real.smoothTransition x = transitionSlope x :=
  (transition_hasDerivAt x).deriv

theorem transitionSlope_nonneg (x : ℝ) : 0 ≤ transitionSlope x := by
  unfold transitionSlope
  exact div_nonneg (mul_nonneg (mul_nonneg (expNegInvGlue.nonneg _) (expNegInvGlue.nonneg _))
    (add_nonneg (sq_nonneg _) (sq_nonneg _))) (sq_nonneg _)

theorem transitionSlope_pos (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1) : 0 < transitionSlope x := by
  unfold transitionSlope
  apply div_pos
  · exact mul_pos (mul_pos (expNegInvGlue.pos_of_pos hx.1)
      (expNegInvGlue.pos_of_pos (by linarith [hx.2])))
      (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (inv_ne_zero hx.1.ne')) (sq_nonneg _))
  · exact sq_pos_of_pos (Real.smoothTransition.pos_denom x)

@[simp] theorem transitionSlope_reflect (x : ℝ) : transitionSlope (1 - x) = transitionSlope x := by
  unfold transitionSlope
  rw [show (1 : ℝ) - (1 - x) = x by ring]
  ring

/-- Actual logistic expression, valid only in the actual nonconstant cell. -/
theorem transitionSlope_logistic (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1) :
    transitionSlope x = (x⁻¹ ^ 2 + (1 - x)⁻¹ ^ 2) /
      (Real.exp (x⁻¹ - (1 - x)⁻¹) + 2 + Real.exp ((1 - x)⁻¹ - x⁻¹)) := by
  let a := expNegInvGlue x
  let b := expNegInvGlue (1 - x)
  have ha : 0 < a := expNegInvGlue.pos_of_pos hx.1
  have hb : 0 < b := expNegInvGlue.pos_of_pos (by linarith [hx.2])
  have hae : a = Real.exp (-x⁻¹) := by simp [a, expNegInvGlue, not_le.mpr hx.1]
  have hbe : b = Real.exp (-(1 - x)⁻¹) := by
    simp [b, expNegInvGlue, not_le.mpr (show 0 < 1 - x by linarith [hx.2])]
  have hratio : (a + b) ^ 2 / (a * b) =
      Real.exp (x⁻¹ - (1 - x)⁻¹) + 2 + Real.exp ((1 - x)⁻¹ - x⁻¹) := by
    calc
      (a + b) ^ 2 / (a * b) = a / b + 2 + b / a := by
        field_simp [ha.ne', hb.ne']
        ring
      _ = _ := by
        rw [hae, hbe, ← Real.exp_sub, ← Real.exp_sub]
        simp only [neg_sub_neg]
        ring
  change a * b * (x⁻¹ ^ 2 + (1 - x)⁻¹ ^ 2) / (a + b) ^ 2 = _
  rw [← hratio]
  field_simp [ha.ne', hb.ne', (add_pos ha hb).ne']

private theorem exponential_tail_bound (v : ℝ) (hv : 4 ≤ v) :
    (v ^ 2 + 16 / 9) * Real.exp (4 / 3 - v) ≤ 8 := by
  let f : ℝ → ℝ := fun u => (u ^ 2 + 16 / 9) * Real.exp (4 / 3 - u)
  have hf : ContDiff ℝ ∞ f := by fun_prop
  have hd (u : ℝ) : HasDerivAt f
      ((2 * u - (u ^ 2 + 16 / 9)) * Real.exp (4 / 3 - u)) u := by
    convert (((hasDerivAt_id u).pow 2).add_const (16 / 9)).mul
      ((Real.hasDerivAt_exp (4 / 3 - u)).comp u
        ((hasDerivAt_const u (4 / 3)).sub (hasDerivAt_id u))) using 1
    · rfl
    · simp only [Function.comp_apply, Pi.pow_apply, id_eq]
      ring
  have hanti : AntitoneOn f (Ici 4) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici 4) hf.continuous.continuousOn
      (hf.differentiable (by simp)).differentiableOn
    intro u hu
    have hu4 : 4 ≤ u := interior_subset hu
    rw [(hd u).deriv]
    exact mul_nonpos_of_nonpos_of_nonneg (by nlinarith) (Real.exp_nonneg _)
  have hfour : f 4 ≤ 8 := by
    change ((4 : ℝ) ^ 2 + 16 / 9) * Real.exp (4 / 3 - 4) ≤ 8
    rw [show (4 : ℝ) / 3 - 4 = -(8 / 3) by ring, Real.exp_neg, ← div_eq_mul_inv]
    apply (div_le_iff₀ (Real.exp_pos _)).mpr
    nlinarith [Real.add_one_le_exp (8 / 3)]
  exact (hanti (by norm_num) (by simpa only [mem_Ici] using hv) hv).trans hfour

private theorem transitionSlope_left_bound (x : ℝ) (hx : 0 < x) (hq : x ≤ 1 / 4) :
    transitionSlope x ≤ 8 := by
  have hx1 : x < 1 := by linarith
  have hxp : 0 < 1 - x := by linarith
  have hv : 4 ≤ x⁻¹ := by
    rw [← one_div]
    exact (le_div_iff₀ hx).mpr (by linarith)
  have hw : (1 - x)⁻¹ ≤ 4 / 3 := by
    rw [← one_div]
    exact (div_le_iff₀ hxp).mpr (by linarith)
  have hwn : 0 ≤ (1 - x)⁻¹ := inv_nonneg.mpr hxp.le
  have hn : 0 ≤ x⁻¹ ^ 2 + (1 - x)⁻¹ ^ 2 := add_nonneg (sq_nonneg _) (sq_nonneg _)
  rw [transitionSlope_logistic x ⟨hx, hx1⟩]
  calc
    _ ≤ (x⁻¹ ^ 2 + (1 - x)⁻¹ ^ 2) / Real.exp (x⁻¹ - (1 - x)⁻¹) := by
      exact div_le_div_of_nonneg_left hn (Real.exp_pos _) (by linarith [Real.exp_nonneg ((1 - x)⁻¹ - x⁻¹)])
    _ = (x⁻¹ ^ 2 + (1 - x)⁻¹ ^ 2) * Real.exp ((1 - x)⁻¹ - x⁻¹) := by
      rw [div_eq_mul_inv, ← Real.exp_neg]
      congr 2
      ring
    _ ≤ (x⁻¹ ^ 2 + 16 / 9) * Real.exp (4 / 3 - x⁻¹) := by
      apply mul_le_mul
      · nlinarith [sq_nonneg ((1 - x)⁻¹ - 4 / 3)]
      · exact Real.exp_le_exp.mpr (by linarith)
      · exact Real.exp_nonneg _
      · positivity
    _ ≤ 8 := exponential_tail_bound _ hv

private theorem transitionSlope_middle_bound (x : ℝ) (hx : x ∈ Icc (1 / 4 : ℝ) (3 / 4)) :
    transitionSlope x ≤ 8 := by
  have hx0 : 0 < x := by linarith [hx.1]
  have hx1 : 0 < 1 - x := by linarith [hx.2]
  have hv : x⁻¹ ≤ 4 := by
    rw [← one_div]
    exact (div_le_iff₀ hx0).mpr (by linarith [hx.1])
  have hw : (1 - x)⁻¹ ≤ 4 := by
    rw [← one_div]
    exact (div_le_iff₀ hx1).mpr (by linarith [hx.2])
  have hv0 : 0 ≤ x⁻¹ := inv_nonneg.mpr hx0.le
  have hw0 : 0 ≤ (1 - x)⁻¹ := inv_nonneg.mpr hx1.le
  have hn : x⁻¹ ^ 2 + (1 - x)⁻¹ ^ 2 ≤ 32 := by nlinarith
  let a := expNegInvGlue x
  let b := expNegInvGlue (1 - x)
  have ha : 0 ≤ a := expNegInvGlue.nonneg _
  have hb : 0 ≤ b := expNegInvGlue.nonneg _
  change a * b * (x⁻¹ ^ 2 + (1 - x)⁻¹ ^ 2) / (a + b) ^ 2 ≤ 8
  apply (div_le_iff₀ (sq_pos_of_pos (Real.smoothTransition.pos_denom x))).mpr
  calc
    _ ≤ a * b * 32 := mul_le_mul_of_nonneg_left hn (mul_nonneg ha hb)
    _ ≤ 8 * (a + b) ^ 2 := by nlinarith [sq_nonneg (a - b)]

/-- A coarse global estimate proved from the literal quotient and exponential tails. -/
theorem transitionSlope_le_eight (x : ℝ) : transitionSlope x ≤ 8 := by
  by_cases hx0 : x ≤ 0
  · simp [transitionSlope, expNegInvGlue.zero_of_nonpos hx0]
  by_cases hx1 : 1 ≤ x
  · simp [transitionSlope, expNegInvGlue.zero_of_nonpos (show 1 - x ≤ 0 by linarith)]
  have hpos : 0 < x := not_le.mp hx0
  have hlt : x < 1 := not_le.mp hx1
  by_cases hl : x ≤ 1 / 4
  · exact transitionSlope_left_bound x hpos hl
  by_cases hr : 3 / 4 ≤ x
  · rw [← transitionSlope_reflect x]
    exact transitionSlope_left_bound (1 - x) (by linarith) (by linarith)
  exact transitionSlope_middle_bound x ⟨le_of_lt (not_le.mp hl), le_of_lt (not_le.mp hr)⟩

private theorem exp_three_lt_twenty_seven : Real.exp 3 < 27 := by
  have he := Real.exp_one_lt_three
  have hp := Real.exp_pos 1
  have hm : 0 < (3 - Real.exp 1) * ((Real.exp 1) ^ 2 + 3 * Real.exp 1 + 9) :=
    mul_pos (by linarith) (by positivity)
  have hrep : Real.exp 3 = (Real.exp 1) ^ 3 := by
    rw [show (3 : ℝ) = 1 + 1 + 1 by norm_num, Real.exp_add, Real.exp_add]
    ring
  rw [hrep]
  nlinarith

/-- Uniform nonzero derivative throughout the actual root quarter source window. -/
theorem transitionSlope_quarter_lower (x : ℝ) (hx : x ∈ Icc (1 / 4 : ℝ) (3 / 4)) :
    1 / 7 ≤ transitionSlope x := by
  have hx0 : 0 < x := by linarith [hx.1]
  have hx1 : 0 < 1 - x := by linarith [hx.2]
  have hvu : x⁻¹ ≤ 4 := by
    rw [← one_div]
    exact (div_le_iff₀ hx0).mpr (by linarith [hx.1])
  have hwu : (1 - x)⁻¹ ≤ 4 := by
    rw [← one_div]
    exact (div_le_iff₀ hx1).mpr (by linarith [hx.2])
  have hvl : 4 / 3 ≤ x⁻¹ := by
    rw [← one_div]
    exact (le_div_iff₀ hx0).mpr (by linarith [hx.2])
  have hwl : 4 / 3 ≤ (1 - x)⁻¹ := by
    rw [← one_div]
    exact (le_div_iff₀ hx1).mpr (by linarith [hx.1])
  have hsum : 4 ≤ x⁻¹ + (1 - x)⁻¹ := by
    have hprod : 0 < x * (1 - x) := mul_pos hx0 hx1
    have heq : x⁻¹ + (1 - x)⁻¹ = 1 / (x * (1 - x)) := by
      field_simp [hx0.ne', hx1.ne']
      ring
    rw [heq]
    apply (le_div_iff₀ hprod).mpr
    nlinarith [sq_nonneg (x - 1 / 2)]
  have hn : 8 ≤ x⁻¹ ^ 2 + (1 - x)⁻¹ ^ 2 := by
    nlinarith [sq_nonneg (x⁻¹ - (1 - x)⁻¹)]
  have he1 : Real.exp (x⁻¹ - (1 - x)⁻¹) < 27 :=
    (Real.exp_lt_exp.mpr (by linarith)).trans exp_three_lt_twenty_seven
  have he2 : Real.exp ((1 - x)⁻¹ - x⁻¹) < 27 :=
    (Real.exp_lt_exp.mpr (by linarith)).trans exp_three_lt_twenty_seven
  rw [transitionSlope_logistic x ⟨hx0, by linarith⟩]
  apply (le_div_iff₀ (by positivity)).mpr
  nlinarith

/-- The selected literal cap gap derivative, with a=R/2 as frozen in actualCap. -/
theorem actualGap_hasDerivAt (r : ℝ) (hr : 0 < r) (y : ℝ) :
    HasDerivAt (capGap r (r / 2))
      ((y / capGap r (r / 2) y) * (1 - transitionSlope (1 - (y / r) ^ 2) / 4)) y := by
  have hb := (transition_hasDerivAt (1 - (y / r) ^ 2)).comp y
    ((hasDerivAt_const y 1).sub (((hasDerivAt_id y).div_const r).pow 2))
  have hd : HasDerivAt (capRadicand r (r / 2))
      (2 * y * (1 - transitionSlope (1 - (y / r) ^ 2) / 4)) y := by
    convert ((hasDerivAt_id y).pow 2).add (hb.const_mul ((r / 2) ^ 2)) using 1
    · rfl
    · simp only [id_eq]
      generalize transitionSlope (1 - (y / r) ^ 2) = b
      field_simp [hr.ne']
      ring_nf
      field_simp [hr.ne']
  have hrad := capRadicand_pos r (r / 2) (by linarith) y
  have hgap := capGap_pos r (r / 2) (by linarith) y
  convert hd.sqrt hrad.ne' using 1
  · rfl
  · change (y / capGap r (r / 2) y) * (1 - transitionSlope (1 - (y / r) ^ 2) / 4) =
      (2 * y * (1 - transitionSlope (1 - (y / r) ^ 2) / 4)) / (2 * capGap r (r / 2) y)
    field_simp [hgap.ne']

/-- The actual gap has derivative bounded by one; no monotonicity is assumed. -/
theorem actualGap_deriv_abs_le_one (r : ℝ) (hr : 0 < r) (y : ℝ) :
    |deriv (capGap r (r / 2)) y| ≤ 1 := by
  rw [(actualGap_hasDerivAt r hr y).deriv, abs_mul]
  have hgap := capGap_pos r (r / 2) (by linarith) y
  have hsq := capGap_sq r (r / 2) (by linarith) y
  have hrad : y ^ 2 ≤ capGap r (r / 2) y ^ 2 := by
    rw [hsq, capRadicand]
    exact le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (capBump_nonneg r y))
  have habs : |y| ≤ capGap r (r / 2) y := by
    nlinarith [sq_abs y, abs_nonneg y]
  have hfirst : |y / capGap r (r / 2) y| ≤ 1 := by
    rw [abs_div, abs_of_pos hgap]
    exact (div_le_iff₀ hgap).mpr (by simpa using habs)
  have hsecond : |1 - transitionSlope (1 - (y / r) ^ 2) / 4| ≤ 1 := by
    exact abs_le.mpr ⟨by linarith [transitionSlope_le_eight (1 - (y / r) ^ 2)],
      by linarith [transitionSlope_nonneg (1 - (y / r) ^ 2)]⟩
  exact (mul_le_mul hfirst hsecond (abs_nonneg _) (by norm_num)).trans (by norm_num)


/-- Actual cell derivative at every interior point, not only at the cosine root. -/
theorem fullPhase_hasDerivAt_halfCell (m : ℕ) (k : Fin (2 * m)) (s : ℝ)
    (hs : s ∈ Ioo (k.val : ℝ) ((k.val : ℝ) + 1)) :
    HasDerivAt (fullPhase m) (-Real.pi * transitionSlope (s - (k.val : ℝ))) s := by
  let q := pairOfHalfIndex m k
  have hc : 2 * (q.1.val : ℝ) + (q.2.val : ℝ) = (k.val : ℝ) := by
    have he : rootParameter m k = crossingParameter m q := rootParameter_eq_crossingParameter m k
    dsimp [rootParameter, crossingParameter] at he
    linarith
  have hh := (transition_hasDerivAt (s - (k.val : ℝ))).comp s
    ((hasDerivAt_id s).sub_const (k.val : ℝ))
  have hd : HasDerivAt (fun u : ℝ =>
      -(q.1.val : ℝ) * (2 * Real.pi) - Real.pi * (q.2.val : ℝ) -
        Real.pi * Real.smoothTransition (u - (k.val : ℝ)))
      (-Real.pi * transitionSlope (s - (k.val : ℝ))) s := by
    convert (hasDerivAt_const s
      (-(q.1.val : ℝ) * (2 * Real.pi) - Real.pi * (q.2.val : ℝ))).sub
      (hh.const_mul Real.pi) using 1
    · rfl
    · ring
  apply hd.congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds hs] with u hu
  have hcell : u - (k.val : ℝ) ∈ Icc 0 1 := by constructor <;> linarith [hu.1, hu.2]
  have hp := fullPhase_on_half m q.1 q.2 (u - (k.val : ℝ)) hcell
  have harg : 2 * (q.1.val : ℝ) + (q.2.val : ℝ) + (u - (k.val : ℝ)) = u := by linarith
  rw [harg] at hp
  exact hp

theorem cosineCoordinate_hasDerivAt_halfCell (m : ℕ) (k : Fin (2 * m)) (s : ℝ)
    (hs : s ∈ Ioo (k.val : ℝ) ((k.val : ℝ) + 1)) :
    HasDerivAt (cosineCoordinate m)
      (Real.pi * Real.sin (fullPhase m s) * transitionSlope (s - (k.val : ℝ))) s := by
  convert (fullPhase_hasDerivAt_halfCell m k s hs).cos using 1
  · rfl
  · ring

/-- A concrete lower bound on the actual cosine derivative in the chosen cap chart. -/
theorem cosineCoordinate_deriv_quarter_lower (m : ℕ) (k : Fin (2 * m)) (s : ℝ)
    (hs : s ∈ Icc ((k.val : ℝ) + 1 / 4) ((k.val : ℝ) + 3 / 4))
    (hc : |cosineCoordinate m s| ≤ 1 / 16) :
    1 / 4 ≤ |deriv (cosineCoordinate m) s| := by
  have hcell : s ∈ Ioo (k.val : ℝ) ((k.val : ℝ) + 1) := by
    constructor <;> linarith [hs.1, hs.2]
  have ht : s - (k.val : ℝ) ∈ Icc (1 / 4 : ℝ) (3 / 4) := by
    constructor <;> linarith [hs.1, hs.2]
  have hsin : 3 / 4 ≤ |Real.sin (fullPhase m s)| := by
    have hid := Real.cos_sq_add_sin_sq (fullPhase m s)
    have hcos : Real.cos (fullPhase m s) ^ 2 ≤ (1 / 16 : ℝ) ^ 2 := by
      have he := (sq_le_sq₀ (abs_nonneg (cosineCoordinate m s)) (by norm_num)).mpr hc
      simpa only [sq_abs, cosineCoordinate] using he
    nlinarith [sq_abs (Real.sin (fullPhase m s)), abs_nonneg (Real.sin (fullPhase m s))]
  rw [(cosineCoordinate_hasDerivAt_halfCell m k s hcell).deriv, abs_mul, abs_mul,
    abs_of_pos Real.pi_pos, abs_of_nonneg (transitionSlope_nonneg _)]
  calc
    (1 / 4 : ℝ) ≤ 3 * (3 / 4) * (1 / 7) := by norm_num
    _ ≤ Real.pi * |Real.sin (fullPhase m s)| * transitionSlope (s - (k.val : ℝ)) := by
      gcongr
      · exact Real.pi_gt_three.le
      · exact transitionSlope_quarter_lower _ ht

/-- Uniform actual inverse bound on its frozen unclamped cap argument interval. -/
theorem actualInverse_deriv_abs_le_four (m : ℕ) (k : Fin (2 * m)) (x : ℝ)
    (hx : |x| < 4 * targetRadius m k) : |deriv (actualInverse m k) x| ≤ 4 := by
  have hs := cosineChart_source_range m k (actualInverse_mem_source m k x)
  have hquarter : actualInverse m k x ∈ Icc ((k.val : ℝ) + 1 / 4) ((k.val : ℝ) + 3 / 4) := by
    dsimp [rootParameter] at hs
    constructor <;> linarith [hs.1, hs.2]
  have hc : |cosineCoordinate m (actualInverse m k x)| ≤ 1 / 16 := by
    rw [actualInverse_cosine_identity m k x hx.le]
    linarith [targetRadius_le m k]
  have hl := cosineCoordinate_deriv_quarter_lower m k _ hquarter hc
  have hp := congrArg abs (actualInverse_derivative_product m k x hx)
  rw [abs_mul, abs_one] at hp
  nlinarith [abs_nonneg (deriv (actualInverse m k) x)]

/-- Literal horizontal cap derivative, computed before any source reparametrization. -/
theorem actualCap_axial_hasDerivAt (m : ℕ) (q : CrossingIndex m) (i : Fin 2) (y : ℝ) :
    HasDerivAt (fun u : ℝ => actualCap m q i u 0)
      (deriv (actualInverse m q.2) (actualCapArgument m q i y) *
        (strandSign i * deriv (capGap (targetRadius m q.2) (targetRadius m q.2 / 2)) y)) y := by
  have hg := ((capGap_smooth (targetRadius m q.2) (targetRadius m q.2 / 2)
    (by linarith [targetRadius_pos m q.2])).differentiable (by simp) y).hasDerivAt
  have hi := ((actualInverse_smooth m q.2).differentiable (by simp) (actualCapArgument m q i y)).hasDerivAt
  simpa only [actualCap, actualCapArgument, Matrix.cons_val_zero, Function.comp_apply] using!
    (hi.comp y (hg.const_mul (strandSign i))).const_add (physicalTranslation m q.1 0)

theorem actualCap_axial_deriv_abs_le_four (m : ℕ) (q : CrossingIndex m) (i : Fin 2) (y : ℝ)
    (hy : |y| < 2 * targetRadius m q.2) :
    |deriv (fun u : ℝ => actualCap m q i u 0) y| ≤ 4 := by
  rw [(actualCap_axial_hasDerivAt m q i y).deriv, abs_mul, abs_mul]
  have hsign : |strandSign i| = 1 := by fin_cases i <;> norm_num [strandSign]
  rw [hsign, one_mul]
  have hi := actualInverse_deriv_abs_le_four m q.2 (actualCapArgument m q i y)
    (actualCapArgument_strict_small m q i y hy)
  have hg := actualGap_deriv_abs_le_one (targetRadius m q.2) (targetRadius_pos m q.2) y
  exact (mul_le_mul hi hg (abs_nonneg _) (by norm_num)).trans (by norm_num)

/-- Actual x/y radial frame determinant about a translated horizontal center. -/
def capRadialDet (m : ℕ) (q : CrossingIndex m) (i : Fin 2) (c y : ℝ) : ℝ :=
  (actualCap m q i y 0 - (physicalTranslation m q.1 0 + c)) * actualCapVelocity m q i y 1 -
    (actualCap m q i y 1 - physicalTranslation m q.1 1) * actualCapVelocity m q i y 0

theorem capRadialDet_eq (m : ℕ) (q : CrossingIndex m) (i : Fin 2) (c y : ℝ) :
    capRadialDet m q i c y = actualInverse m q.2 (actualCapArgument m q i y) - c -
      y * deriv (fun u : ℝ => actualCap m q i u 0) y := by
  simp [capRadialDet, actualCap, actualCapVelocity]

private theorem cap_transverse_product_bound (m : ℕ) (q : CrossingIndex m) (i : Fin 2) (y : ℝ)
    (hy : |y| ≤ 3 * targetRadius m q.2 / 2) :
    |y * deriv (fun u : ℝ => actualCap m q i u 0) y| ≤ 3 / 32 := by
  have hy2 : |y| < 2 * targetRadius m q.2 := by linarith [targetRadius_pos m q.2]
  have hd := actualCap_axial_deriv_abs_le_four m q i y hy2
  have hR := targetRadius_pos m q.2
  rw [abs_mul]
  calc
    _ ≤ (3 * targetRadius m q.2 / 2) * 4 := mul_le_mul hy hd (abs_nonneg _) (by positivity)
    _ ≤ 3 / 32 := by linarith [targetRadius_le m q.2]

/-- The left-end cap has strictly negative radial determinant about the actual lens center. -/
theorem capRadialDet_center_right_neg (m : ℕ) (q : CrossingIndex m) (i : Fin 2) (y : ℝ)
    (hy : |y| ≤ 3 * targetRadius m q.2 / 2) :
    capRadialDet m q i ((q.2.val : ℝ) + 1) y < -(5 / 32) := by
  rw [capRadialDet_eq]
  have hs := cosineChart_source_range m q.2
    (actualInverse_mem_source m q.2 (actualCapArgument m q i y))
  dsimp [rootParameter] at hs
  have hp := abs_le.mp (cap_transverse_product_bound m q i y hy)
  linarith [hs.2, hp.1]

/-- The right-end cap has strictly positive radial determinant about the actual lens center. -/
theorem capRadialDet_center_left_pos (m : ℕ) (q : CrossingIndex m) (i : Fin 2) (y : ℝ)
    (hy : |y| ≤ 3 * targetRadius m q.2 / 2) :
    5 / 32 < capRadialDet m q i (q.2.val : ℝ) y := by
  rw [capRadialDet_eq]
  have hs := cosineChart_source_range m q.2
    (actualInverse_mem_source m q.2 (actualCapArgument m q i y))
  dsimp [rootParameter] at hs
  have hp := abs_le.mp (cap_transverse_product_bound m q i y hy)
  linarith [hs.1, hp.2]

/-- Literal center between the two indexed crossing roots. -/
def lensCenter (m : ℕ) (p : Fin 2) (j : Fin (2 * m - 1)) : Plane :=
  ![physicalTranslation m p 0 + (j.val : ℝ) + 1, physicalTranslation m p 1]

/-- Actual source orientation of each little lens, in standard x/y coordinates. -/
def lensOrientation (m : ℕ) (p : Fin 2) (j : Fin (2 * m - 1)) : ℝ :=
  (if p = 0 then 1 else -1) * (1 - 2 * ((j.val % 2 : ℕ) : ℝ))

theorem lensOrientation_sq (m : ℕ) (p : Fin 2) (j : Fin (2 * m - 1)) :
    lensOrientation m p j ^ 2 = 1 := by
  have hj : j.val % 2 = 0 ∨ j.val % 2 = 1 := by omega
  fin_cases p <;> rcases hj with hj | hj <;> norm_num [lensOrientation, hj]

theorem lensOrientation_ne_zero (m : ℕ) (p : Fin 2) (j : Fin (2 * m - 1)) :
    lensOrientation m p j ≠ 0 := by
  intro he
  have hs := lensOrientation_sq m p j
  rw [he] at hs
  norm_num at hs

/-- The finite cycle bijection selects exactly the literal two physical strands. -/
theorem smallCycleDart_literal (m : ℕ) (hm : 0 < m) (p : Fin 2) (j : Fin (2 * m - 1)) (b : Fin 2) :
    smallCycleDart m hm p j b = ((p, if p = b then leftHalf m j else rightHalf m j), b) := by
  change dartCycleMap m hm (Sum.inl ((p, j), b)) = _
  fin_cases p <;> fin_cases b <;> rfl

private theorem rotate_two_rev (b : Fin 2) : finRotate 2 b = Fin.rev b := by
  fin_cases b <;> decide

/-- Actual source successor before reconnecting switches root but preserves strand label. -/
theorem sourceSuccessor_smallCycleDart (m : ℕ) (hm : 0 < m) (p : Fin 2)
    (j : Fin (2 * m - 1)) (b : Fin 2) :
    sourceSuccessor m (smallCycleDart m hm p j b) =
      ((p, if p = b then rightHalf m j else leftHalf m j), b) := by
  have he := congrArg (crossingSwap m) (smallCycleDart_step m hm p j b)
  have hh : sourceSuccessor m (smallCycleDart m hm p j b) =
      crossingSwap m (smallCycleDart m hm p j (finRotate 2 b)) := by
    simpa [seifertSuccessor, crossingSwap] using he
  rw [hh, rotate_two_rev, smallCycleDart_literal]
  fin_cases p <;> fin_cases b <;> rfl

/-- Each surviving lens old arc has adjacent actual source roots exactly one clock apart. -/
theorem smallCycleDart_source_gap (m : ℕ) (hm : 0 < m) (p : Fin 2)
    (j : Fin (2 * m - 1)) (b : Fin 2) :
    dartClock m (sourceSuccessor m (smallCycleDart m hm p j b)) =
      dartClock m (smallCycleDart m hm p j b) + 1 := by
  rw [sourceSuccessor_smallCycleDart, smallCycleDart_literal]
  fin_cases p <;> fin_cases b <;>
    norm_num [dartClock, sourceClock, traversalClock, physicalBoxTraversal, rootParameter, leftHalf, rightHalf] <;> ring

theorem smallCycleDart_wrap_zero (m : ℕ) (hm : 0 < m) (p : Fin 2)
    (j : Fin (2 * m - 1)) (b : Fin 2) :
    wrapOffset m (smallCycleDart m hm p j b) = 0 := by
  have he := smallCycleDart_source_gap m hm p j b
  simp only [wrapOffset, ite_eq_left (show dartClock m (smallCycleDart m hm p j b) <
    dartClock m (sourceSuccessor m (smallCycleDart m hm p j b)) by linarith)]

/-- Actual old-arc clock lies strictly between these literal adjacent roots. -/
theorem lensOldClock_bounds (m : ℕ) (hm : 0 < m) (p : Fin 2)
    (j : Fin (2 * m - 1)) (b : Fin 2) (t : ℝ) (ht : t ∈ Icc 0 1) :
    oldClock m (smallCycleDart m hm p j b) t ∈
      Ioo (dartClock m (smallCycleDart m hm p j b))
        (dartClock m (smallCycleDart m hm p j b) + 1) := by
  have hs := oldClockStart_bounds m (smallCycleDart m hm p j b)
  have he := oldClockEnd_bounds m (smallCycleDart m hm p j b)
  have ht' := oldClock_mem_interval m (smallCycleDart m hm p j b) t ht
  rw [nextRootClock, smallCycleDart_wrap_zero, smallCycleDart_source_gap, add_zero] at he
  constructor <;> linarith [hs.1, he.2, ht'.1, ht'.2]

def lensOldParameter (m : ℕ) (hm : 0 < m) (p : Fin 2)
    (j : Fin (2 * m - 1)) (b : Fin 2) (t : ℝ) : ℝ :=
  boxParameter m (physicalBoxTraversal p b) (oldClock m (smallCycleDart m hm p j b) t)

theorem lensOldParameter_eq (m : ℕ) (hm : 0 < m) (p : Fin 2)
    (j : Fin (2 * m - 1)) (b : Fin 2) (t : ℝ) :
    lensOldParameter m hm p j b t =
      rootParameter m (if p = b then leftHalf m j else rightHalf m j) +
        boxOrientation (physicalBoxTraversal p b) *
          (oldClock m (smallCycleDart m hm p j b) t - dartClock m (smallCycleDart m hm p j b)) := by
  fin_cases p <;> fin_cases b <;>
    norm_num [lensOldParameter, smallCycleDart_literal, boxParameter, boxOrientation,
      physicalBoxTraversal, boxStart, boxPhaseStart, dartClock, sourceClock, traversalClock,
      rootParameter, leftHalf, rightHalf] <;> ring

/-- Complete closed old pieces lie in the actual open phase interval between their two roots. -/
theorem lensOldParameter_bounds (m : ℕ) (hm : 0 < m) (p : Fin 2)
    (j : Fin (2 * m - 1)) (b : Fin 2) (t : ℝ) (ht : t ∈ Icc 0 1) :
    lensOldParameter m hm p j b t ∈ Ioo ((j.val : ℝ) + 1 / 2) ((j.val : ℝ) + 3 / 2) := by
  have hs := lensOldClock_bounds m hm p j b t ht
  rw [lensOldParameter_eq]
  fin_cases p <;> fin_cases b <;>
    norm_num [smallCycleDart_literal, boxOrientation, physicalBoxTraversal, rootParameter, leftHalf, rightHalf] at hs ⊢ <;>
      constructor <;> linarith [hs.1, hs.2]

theorem lensOldClock_fundamental (m : ℕ) (hm : 0 < m) (p : Fin 2)
    (j : Fin (2 * m - 1)) (b : Fin 2) (t : ℝ) (ht : t ∈ Icc 0 1) :
    oldClock m (smallCycleDart m hm p j b) t ∈ Ico 0 (period m) := by
  have hs := lensOldClock_bounds m hm p j b t ht
  have hd := dartClock_margins m (smallCycleDart m hm p j b)
  constructor <;> linarith [hs.1, hs.2, hd.1, hd.2]

private theorem traversalClock_boxParameter (m : ℕ) (b : Fin 4) (t : ℝ) :
    traversalClock m b (boxParameter m b t) = t := by
  fin_cases b <;>
    norm_num [traversalClock, boxParameter, boxOrientation, boxStart, boxPhaseStart] <;> ring

theorem lensOldClock_mem_box (m : ℕ) (hm : 0 < m) (p : Fin 2)
    (j : Fin (2 * m - 1)) (b : Fin 2) (t : ℝ) (ht : t ∈ Icc 0 1) :
    oldClock m (smallCycleDart m hm p j b) t ∈
      Icc (boxStart m (physicalBoxTraversal p b))
        (boxStart m (physicalBoxTraversal p b) + width m) := by
  have hs := lensOldParameter_bounds m hm p j b t ht
  have hj : (j.val : ℝ) + 2 ≤ 2 * (m : ℝ) := by
    exact_mod_cast (show j.val + 2 ≤ 2 * m from by have hj := j.isLt; omega)
  have hparam : lensOldParameter m hm p j b t ∈ Icc (-1) (width m - 1) := by
    dsimp [width]
    have hj0 := Nat.cast_nonneg (α := ℝ) j.val
    constructor <;> linarith [hs.1, hs.2]
  have he := traversalClock_mem_box m (physicalBoxTraversal p b) (lensOldParameter m hm p j b t) hparam
  simpa only [lensOldParameter, traversalClock_boxParameter] using he

/-- Literal actual box coordinates for every point of each closed old lens piece. -/
theorem oldLensArc_formula (m : ℕ) (hm : 0 < m) (p : Fin 2)
    (j : Fin (2 * m - 1)) (b : Fin 2) (t : ℝ) (ht : t ∈ Icc 0 1) :
    oldArc m (smallCycleDart m hm p j b) t =
      ![physicalTranslation m p 0 + lensOldParameter m hm p j b t,
        physicalTranslation m p 1 + strandSign b * Real.cos (fullPhase m (lensOldParameter m hm p j b t))] := by
  rw [oldArc, Function.comp_apply, clockCurve,
    projectedCurve_scaled_exp m _ (lensOldClock_fundamental m hm p j b t ht),
    rawProjected_box_source m _ _ (lensOldClock_mem_box m hm p j b t ht),
    physicalBoxTraversal_translation, physicalBoxTraversal_label]
  ext a
  fin_cases a <;> simp [PlanarLift.projection, planarStrand, lensOldParameter]

/-- No cosine root occurs in the actual open interval between two adjacent indexed roots. -/
theorem cosine_ne_zero_between_adjacent (m : ℕ) (j : Fin (2 * m - 1)) (s : ℝ)
    (hs : s ∈ Ioo ((j.val : ℝ) + 1 / 2) ((j.val : ℝ) + 3 / 2)) :
    Real.cos (fullPhase m s) ≠ 0 := by
  intro hz
  obtain ⟨k, hk⟩ := (cos_fullPhase_zero_iff m s).mp hz
  have hleft : (j.val : ℝ) < (k.val : ℝ) := by linarith [hs.1]
  have hright : (k.val : ℝ) < (j.val : ℝ) + 1 := by linarith [hs.2]
  have hleftN : j.val < k.val := by exact_mod_cast hleft
  have hrightN : k.val < j.val + 1 := by exact_mod_cast hright
  omega

/-- Whole closed old pieces never meet the actual lens center-height line. -/
theorem oldLensArc_height_ne_center (m : ℕ) (hm : 0 < m) (p : Fin 2)
    (j : Fin (2 * m - 1)) (b : Fin 2) (t : ℝ) (ht : t ∈ Icc 0 1) :
    oldArc m (smallCycleDart m hm p j b) t 1 ≠ lensCenter m p j 1 := by
  rw [oldLensArc_formula m hm p j b t ht]
  simp only [lensCenter, Matrix.cons_val_one, Matrix.cons_val_zero]
  have hc := cosine_ne_zero_between_adjacent m j (lensOldParameter m hm p j b t)
    (lensOldParameter_bounds m hm p j b t ht)
  have hb : strandSign b ≠ 0 := by fin_cases b <;> norm_num [strandSign]
  intro he
  have hp : strandSign b * Real.cos (fullPhase m (lensOldParameter m hm p j b t)) = 0 := by linarith
  exact hc ((mul_eq_zero.mp hp).resolve_left hb)

/-- Complete old image membership decoded by the actual cycle bijection. -/
theorem oldPieceImage_lens_iff (m : ℕ) (hm : 0 < m) (p : Fin 2) (j : Fin (2 * m - 1)) (z : Plane) :
    z ∈ oldPieceImage m hm (some (p, j)) ↔
      ∃ b : Fin 2, ∃ t : ℝ, t ∈ Icc 0 1 ∧ oldArc m (smallCycleDart m hm p j b) t = z := by
  constructor
  · rintro ⟨d, t, hd, ht, hz⟩
    obtain ⟨b, hb⟩ := (small_cycle_label_iff m hm p j d).mp hd
    subst d
    exact ⟨b, t, ht, hz⟩
  · rintro ⟨b, t, ht, hz⟩
    exact ⟨smallCycleDart m hm p j b, t,
      (small_cycle_label_iff m hm p j _).mpr ⟨b, rfl⟩, ht, hz⟩

/-- Complete cap image membership decoded by the actual source predecessor. -/
theorem capPieceImage_lens_iff (m : ℕ) (hm : 0 < m) (p : Fin 2) (j : Fin (2 * m - 1)) (z : Plane) :
    z ∈ capPieceImage m hm (some (p, j)) ↔
      ∃ b : Fin 2, ∃ t : ℝ,
        t ∈ Icc (-portalTime m (sourceSuccessor m (smallCycleDart m hm p j b)).1)
          (portalTime m (sourceSuccessor m (smallCycleDart m hm p j b)).1) ∧
        capArc m (sourceSuccessor m (smallCycleDart m hm p j b)) t = z := by
  constructor
  · rintro ⟨e, t, he, ht, hz⟩
    obtain ⟨b, hb⟩ := (small_cycle_label_iff m hm p j ((sourceSuccessor m).symm e)).mp he
    have he' : e = sourceSuccessor m (smallCycleDart m hm p j b) := by
      simpa using congrArg (sourceSuccessor m) hb
    subst e
    exact ⟨b, t, ht, hz⟩
  · rintro ⟨b, t, ht, hz⟩
    refine ⟨sourceSuccessor m (smallCycleDart m hm p j b), t, ?_, ht, hz⟩
    simp only [Equiv.symm_apply_apply]
    exact (small_cycle_label_iff m hm p j _).mpr ⟨b, rfl⟩

@[simp] theorem capArc_zero (m : ℕ) (e : CrossingDart m) :
    capArc m e 0 = actualCap m e.1 (capForIncoming m e.1 e.2) 0 := by
  simp only [capArc, orientedActualCap, mul_zero]

theorem capArc_height_formula (m : ℕ) (e : CrossingDart m) (t : ℝ) :
    capArc m e t 1 = physicalTranslation m e.1.1 1 + capSourceDirection m e.1 * t := rfl

private theorem cap_zero_right_of_integer (m : ℕ) (p : Fin 2) (k : Fin (2 * m)) (i : Fin 2) :
    physicalTranslation m p 0 + (k.val : ℝ) < actualCap m (p, k) i 0 0 := by
  have hs := cosineChart_source_range m k (actualInverse_mem_source m k (actualCapArgument m (p, k) i 0))
  dsimp [rootParameter] at hs
  change physicalTranslation m p 0 + (k.val : ℝ) <
    physicalTranslation m p 0 + actualInverse m k (actualCapArgument m (p, k) i 0)
  linarith [hs.1]

private theorem cap_zero_left_of_next_integer (m : ℕ) (p : Fin 2) (k : Fin (2 * m)) (i : Fin 2) :
    actualCap m (p, k) i 0 0 < physicalTranslation m p 0 + (k.val : ℝ) + 1 := by
  have hs := cosineChart_source_range m k (actualInverse_mem_source m k (actualCapArgument m (p, k) i 0))
  dsimp [rootParameter] at hs
  change physicalTranslation m p 0 + actualInverse m k (actualCapArgument m (p, k) i 0) <
    physicalTranslation m p 0 + (k.val : ℝ) + 1
  linarith [hs.2]

/-- Actual right cap source selected by the literal source successor. -/
def rightCapDart (m : ℕ) (hm : 0 < m) (p : Fin 2) (j : Fin (2 * m - 1)) : CrossingDart m :=
  sourceSuccessor m (smallCycleDart m hm p j p)

def rightCapPoint (m : ℕ) (hm : 0 < m) (p : Fin 2) (j : Fin (2 * m - 1)) : Plane :=
  capArc m (rightCapDart m hm p j) 0

theorem rightCapDart_literal (m : ℕ) (hm : 0 < m) (p : Fin 2) (j : Fin (2 * m - 1)) :
    rightCapDart m hm p j = ((p, rightHalf m j), p) := by
  rw [rightCapDart, sourceSuccessor_smallCycleDart]
  simp

theorem rightCapPoint_positiveRay (m : ℕ) (hm : 0 < m) (p : Fin 2) (j : Fin (2 * m - 1)) :
    rightCapPoint m hm p j 1 = lensCenter m p j 1 ∧
      lensCenter m p j 0 < rightCapPoint m hm p j 0 := by
  rw [rightCapPoint, rightCapDart_literal, capArc_zero]
  constructor
  · simp [actualCap, lensCenter]
  · simpa only [lensCenter, Matrix.cons_val_zero, rightHalf, Nat.cast_add, Nat.cast_one, add_assoc] using
      cap_zero_right_of_integer m p (rightHalf m j) (capForIncoming m (p, rightHalf m j) p)

theorem rightCapPoint_mem_pieceImage (m : ℕ) (hm : 0 < m) (p : Fin 2) (j : Fin (2 * m - 1)) :
    rightCapPoint m hm p j ∈ pieceImage m hm (some (p, j)) := by
  apply Or.inr
  rw [capPieceImage_lens_iff]
  refine ⟨p, 0, ?_, rfl⟩
  have hpos := (portalTime_pos m (sourceSuccessor m (smallCycleDart m hm p j p)).1).le
  exact ⟨neg_nonpos.mpr hpos, hpos⟩

/-- The one positive-real-ray geometric point is derived from complete actual old/cap ranges. -/
theorem pieceImage_positiveRay_unique (m : ℕ) (hm : 0 < m) (p : Fin 2)
    (j : Fin (2 * m - 1)) (z : Plane) (hz : z ∈ pieceImage m hm (some (p, j)))
    (hy : z 1 = lensCenter m p j 1) (hx : lensCenter m p j 0 < z 0) :
    z = rightCapPoint m hm p j := by
  rcases hz with hz | hz
  · obtain ⟨b, t, ht, hz⟩ := (oldPieceImage_lens_iff m hm p j z).mp hz
    exact (oldLensArc_height_ne_center m hm p j b t ht (hz ▸ hy)).elim
  · obtain ⟨b, t, ht, hz⟩ := (capPieceImage_lens_iff m hm p j z).mp hz
    have hp : (sourceSuccessor m (smallCycleDart m hm p j b)).1.1 = p := by
      rw [sourceSuccessor_smallCycleDart]
    have ht0 : t = 0 := by
      have he := congrFun hz 1
      rw [capArc_height_formula, hp, hy] at he
      have hm' : capSourceDirection m (sourceSuccessor m (smallCycleDart m hm p j b)).1 * t = 0 := by
        simpa only [lensCenter, Matrix.cons_val_one] using (add_eq_left.mp he)
      exact (mul_eq_zero.mp hm').resolve_left (capSourceDirection_ne_zero m _)
    subst t
    by_cases hb : p = b
    · subst b
      exact hz.symm
    · have hleft : sourceSuccessor m (smallCycleDart m hm p j b) = ((p, leftHalf m j), b) := by
        rw [sourceSuccessor_smallCycleDart, ite_eq_right hb]
      rw [hleft, capArc_zero] at hz
      have hn := cap_zero_left_of_next_integer m p (leftHalf m j) (capForIncoming m (p, leftHalf m j) b)
      have hn' : z 0 < lensCenter m p j 0 := by
        rw [← hz]
        simpa only [lensCenter, Matrix.cons_val_zero, leftHalf] using hn
      exact (not_lt_of_gt hx hn').elim

/-- Exact one-winding input: one actual Circle source lies on the positive real ray. -/
theorem existsUnique_lens_positiveRay (m : ℕ) (hm : 0 < m) (p : Fin 2) (j : Fin (2 * m - 1)) :
    ∃! z : Circle,
      actualSeifertCircle m hm (some (p, j)) z 1 = lensCenter m p j 1 ∧
      lensCenter m p j 0 < actualSeifertCircle m hm (some (p, j)) z 0 := by
  have hmem : rightCapPoint m hm p j ∈ range (actualSeifertCircle m hm (some (p, j))) := by
    rw [actualSeifertCircle_range]
    exact rightCapPoint_mem_pieceImage m hm p j
  obtain ⟨z, hz⟩ := hmem
  refine ⟨z, ?_, ?_⟩
  · change actualSeifertCircle m hm (some (p, j)) z 1 = lensCenter m p j 1 ∧
      lensCenter m p j 0 < actualSeifertCircle m hm (some (p, j)) z 0
    rw [hz]
    exact rightCapPoint_positiveRay m hm p j
  intro w hw
  apply (actualSeifertCircle_isSmoothEmbedding m hm (some (p, j))).isEmbedding.injective
  have hwmem : actualSeifertCircle m hm (some (p, j)) w ∈ pieceImage m hm (some (p, j)) := by
    rw [← actualSeifertCircle_range]
    exact mem_range_self w
  exact (pieceImage_positiveRay_unique m hm p j _ hwmem hw.1 hw.2).trans hz.symm

/-- Literal centered complex coordinate of the actual current little Seifert circle. -/
def lensComplexCurve (m : ℕ) (hm : 0 < m) (p : Fin 2) (j : Fin (2 * m - 1)) (z : Circle) : ℂ :=
  ⟨actualSeifertCircle m hm (some (p, j)) z 0 - lensCenter m p j 0,
    actualSeifertCircle m hm (some (p, j)) z 1 - lensCenter m p j 1⟩

theorem lensComplexCurve_contMDiff (m : ℕ) (hm : 0 < m) (p : Fin 2) (j : Fin (2 * m - 1)) :
    ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ (lensComplexCurve m hm p j) := by
  have hf := (actualSeifertCircle_isSmoothEmbedding m hm (some (p, j))).contMDiff
  have hx : ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞
      (fun z => actualSeifertCircle m hm (some (p, j)) z 0 - lensCenter m p j 0) :=
    ((ContinuousLinearMap.proj 0 : Plane →L[ℝ] ℝ).contDiff.contMDiff.comp hf).sub contMDiff_const
  have hy : ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞
      (fun z => actualSeifertCircle m hm (some (p, j)) z 1 - lensCenter m p j 1) :=
    ((ContinuousLinearMap.proj 1 : Plane →L[ℝ] ℝ).contDiff.contMDiff.comp hf).sub contMDiff_const
  have heq : lensComplexCurve m hm p j = fun z =>
      ((actualSeifertCircle m hm (some (p, j)) z 0 - lensCenter m p j 0 : ℝ) : ℂ) +
        (actualSeifertCircle m hm (some (p, j)) z 1 - lensCenter m p j 1) • Complex.I := by
    funext z
    apply Complex.ext <;> simp [lensComplexCurve]
  rw [heq]
  exact (Complex.ofRealCLM.contDiff.contMDiff.comp hx).add (hy.smul contMDiff_const)

theorem lensComplexCurve_unique_positiveRay (m : ℕ) (hm : 0 < m) (p : Fin 2) (j : Fin (2 * m - 1)) :
    ∃! z : Circle, (lensComplexCurve m hm p j z).im = 0 ∧ 0 < (lensComplexCurve m hm p j z).re := by
  obtain ⟨z, hz, huniq⟩ := existsUnique_lens_positiveRay m hm p j
  refine ⟨z, ?_, ?_⟩
  · constructor <;> dsimp [lensComplexCurve] <;> linarith [hz.1, hz.2]
  · intro w hw
    apply huniq w
    constructor <;> dsimp [lensComplexCurve] at hw <;> linarith [hw.1, hw.2]

/-- Actual half-cell formula with the literal single Fin(2m) source index. -/
theorem fullPhase_halfCell_formula (m : ℕ) (k : Fin (2 * m)) (s : ℝ)
    (hs : s ∈ Icc (k.val : ℝ) ((k.val : ℝ) + 1)) :
    fullPhase m s = -(k.val : ℝ) * Real.pi - Real.pi * Real.smoothTransition (s - (k.val : ℝ)) := by
  let q := pairOfHalfIndex m k
  have hc : 2 * (q.1.val : ℝ) + (q.2.val : ℝ) = (k.val : ℝ) := by
    have he : rootParameter m k = crossingParameter m q := rootParameter_eq_crossingParameter m k
    dsimp [rootParameter, crossingParameter] at he
    linarith
  have hu : s - (k.val : ℝ) ∈ Icc 0 1 := by constructor <;> linarith [hs.1, hs.2]
  have hp := fullPhase_on_half m q.1 q.2 (s - (k.val : ℝ)) hu
  have harg : 2 * (q.1.val : ℝ) + (q.2.val : ℝ) + (s - (k.val : ℝ)) = s := by linarith
  rw [harg] at hp
  calc
    fullPhase m s = _ := hp
    _ = -(2 * (q.1.val : ℝ) + (q.2.val : ℝ)) * Real.pi -
        Real.pi * Real.smoothTransition (s - (k.val : ℝ)) := by ring
    _ = _ := by rw [hc]

theorem fullPhase_relative_root (m : ℕ) (k : Fin (2 * m)) (s : ℝ)
    (hs : s ∈ Icc (k.val : ℝ) ((k.val : ℝ) + 1)) :
    fullPhase m s = fullPhase m (rootParameter m k) -
      Real.pi * (Real.smoothTransition (s - (k.val : ℝ)) - 1 / 2) := by
  have hr : rootParameter m k ∈ Icc (k.val : ℝ) ((k.val : ℝ) + 1) := by
    dsimp [rootParameter]
    constructor <;> linarith
  rw [fullPhase_halfCell_formula m k s hs, fullPhase_halfCell_formula m k _ hr]
  rw [show rootParameter m k - (k.val : ℝ) = 1 / 2 by dsimp [rootParameter]; ring,
    (smoothTransition_midpoint_iff (1 / 2 : ℝ)).mpr rfl]
  ring

theorem sine_relative_root (m : ℕ) (k : Fin (2 * m)) (s : ℝ)
    (hs : s ∈ Icc (k.val : ℝ) ((k.val : ℝ) + 1)) :
    Real.sin (fullPhase m s) = (2 * ((k.val % 2 : ℕ) : ℝ) - 1) *
      Real.cos (Real.pi * (Real.smoothTransition (s - (k.val : ℝ)) - 1 / 2)) := by
  rw [fullPhase_relative_root m k s hs, Real.sin_sub, rootParameter_sin, rootParameter_cos]
  ring

private theorem parityFactor_sq (k : ℕ) : (2 * ((k % 2 : ℕ) : ℝ) - 1) ^ 2 = 1 := by
  have hk : k % 2 = 0 ∨ k % 2 = 1 := by omega
  rcases hk with hk | hk <;> norm_num [hk]

/-- Signed actual sine is nonnegative on the whole closed half-cell, including flat seams. -/
theorem signed_sine_halfCell_nonneg (m : ℕ) (k : Fin (2 * m)) (s : ℝ)
    (hs : s ∈ Icc (k.val : ℝ) ((k.val : ℝ) + 1)) :
    0 ≤ (2 * ((k.val % 2 : ℕ) : ℝ) - 1) * Real.sin (fullPhase m s) := by
  have harg : Real.pi * (Real.smoothTransition (s - (k.val : ℝ)) - 1 / 2) ∈
      Icc (-(Real.pi / 2)) (Real.pi / 2) := by
    have h0 := Real.smoothTransition.nonneg (s - (k.val : ℝ))
    have h1 := Real.smoothTransition.le_one (s - (k.val : ℝ))
    constructor <;> nlinarith [Real.pi_pos]
  rw [sine_relative_root m k s hs, ← mul_assoc, ← pow_two, parityFactor_sq, one_mul]
  exact Real.cos_nonneg_of_mem_Icc harg

def lensPhaseSign (m : ℕ) (j : Fin (2 * m - 1)) : ℝ := 2 * ((j.val % 2 : ℕ) : ℝ) - 1

theorem lensPhaseSign_sq (m : ℕ) (j : Fin (2 * m - 1)) : lensPhaseSign m j ^ 2 = 1 :=
  parityFactor_sq j.val

theorem lensPhaseSign_ne_zero (m : ℕ) (j : Fin (2 * m - 1)) : lensPhaseSign m j ≠ 0 := by
  intro he
  have hs := lensPhaseSign_sq m j
  rw [he] at hs
  norm_num at hs

/-- Actual cosine at the literal integer lens midpoint; no phase linearity is assumed. -/
theorem cosineCoordinate_center (m : ℕ) (j : Fin (2 * m - 1)) :
    cosineCoordinate m ((j.val : ℝ) + 1) = lensPhaseSign m j := by
  have hs : (j.val : ℝ) + 1 ∈ Icc ((leftHalf m j).val : ℝ) (((leftHalf m j).val : ℝ) + 1) := by
    simp only [leftHalf]
    constructor <;> linarith
  have hp := fullPhase_relative_root m (leftHalf m j) ((j.val : ℝ) + 1) hs
  have hu : (j.val : ℝ) + 1 - ((leftHalf m j).val : ℝ) = 1 := by simp [leftHalf]
  rw [hu, Real.smoothTransition.one] at hp
  have hp' : fullPhase m ((j.val : ℝ) + 1) = fullPhase m (rootParameter m (leftHalf m j)) - Real.pi / 2 := by
    rw [hp]
    ring
  rw [cosineCoordinate, hp', Real.cos_sub, Real.cos_pi_div_two, Real.sin_pi_div_two,
    rootParameter_cos, rootParameter_sin]
  simp [lensPhaseSign, leftHalf]

/-- Strict actual cosine sign between consecutive roots, proved by IVT and root exhaustion. -/
theorem lensSigned_cosine_pos (m : ℕ) (j : Fin (2 * m - 1)) (s : ℝ)
    (hs : s ∈ Ioo ((j.val : ℝ) + 1 / 2) ((j.val : ℝ) + 3 / 2)) :
    0 < lensPhaseSign m j * cosineCoordinate m s := by
  let f : ℝ → ℝ := fun u => lensPhaseSign m j * cosineCoordinate m u
  have hf : Continuous f := continuous_const.mul (cosineCoordinate_smooth m).continuous
  have hcenter : f ((j.val : ℝ) + 1) = 1 := by
    dsimp [f]
    rw [cosineCoordinate_center]
    simpa only [pow_two] using lensPhaseSign_sq m j
  have hne (u : ℝ) (hu : u ∈ Ioo ((j.val : ℝ) + 1 / 2) ((j.val : ℝ) + 3 / 2)) : f u ≠ 0 :=
    mul_ne_zero (lensPhaseSign_ne_zero m j) (cosine_ne_zero_between_adjacent m j u hu)
  change 0 < f s
  by_contra hpos
  have hn : f s ≤ 0 := le_of_not_gt hpos
  by_cases hc : s ≤ (j.val : ℝ) + 1
  · obtain ⟨u, hu, he⟩ := intermediate_value_Icc hc hf.continuousOn
      (show (0 : ℝ) ∈ Icc (f s) (f ((j.val : ℝ) + 1)) from ⟨hn, by rw [hcenter]; norm_num⟩)
    have hu' : u ∈ Ioo ((j.val : ℝ) + 1 / 2) ((j.val : ℝ) + 3 / 2) := by
      constructor <;> linarith [hs.1, hu.1, hu.2]
    exact hne u hu' he
  · have hc' : (j.val : ℝ) + 1 ≤ s := (le_of_not_ge hc)
    obtain ⟨u, hu, he⟩ := intermediate_value_Icc' hc' hf.continuousOn
      (show (0 : ℝ) ∈ Icc (f s) (f ((j.val : ℝ) + 1)) from ⟨hn, by rw [hcenter]; norm_num⟩)
    have hu' : u ∈ Ioo ((j.val : ℝ) + 1 / 2) ((j.val : ℝ) + 3 / 2) := by
      constructor <;> linarith [hs.2, hu.1, hu.2]
    exact hne u hu' he

/-- The literal decreasing half-turn schedule is actually antitone on the full real source. -/
theorem fullPhase_antitone (m : ℕ) : Antitone (fullPhase m) := by
  intro s t hst
  dsimp [fullPhase, pairPhase]
  apply mul_le_mul_of_nonneg_left _ Real.pi_pos.le
  apply Finset.sum_le_sum
  intro k hk
  have h0 := Real.smoothTransition.monotone (show s - 2 * (k.val : ℝ) ≤ t - 2 * (k.val : ℝ) by linarith)
  have h1 := Real.smoothTransition.monotone
    (show s - (2 * (k.val : ℝ) + 1) ≤ t - (2 * (k.val : ℝ) + 1) by linarith)
  linarith

theorem fullPhase_deriv_nonpos (m : ℕ) (s : ℝ) : deriv (fullPhase m) s ≤ 0 :=
  (fullPhase_antitone m).deriv_nonpos

theorem cosineCoordinate_deriv_eq (m : ℕ) (s : ℝ) :
    deriv (cosineCoordinate m) s = -Real.sin (fullPhase m s) * deriv (fullPhase m) s := by
  have hd : HasDerivAt (fullPhase m) (deriv (fullPhase m) s) s :=
    ((pairPhase_smooth m (-1) (-1)).differentiable (by simp) s).hasDerivAt
  change deriv (fun u : ℝ => Real.cos (fullPhase m u)) s = _
  exact hd.cos.deriv

theorem rightHalf_parityFactor (m : ℕ) (j : Fin (2 * m - 1)) :
    2 * (((rightHalf m j).val % 2 : ℕ) : ℝ) - 1 = -lensPhaseSign m j := by
  have hj : j.val % 2 = 0 ∨ j.val % 2 = 1 := by omega
  rcases hj with hj | hj
  · have hr : (j.val + 1) % 2 = 1 := by omega
    norm_num [rightHalf, lensPhaseSign, hj, hr]
  · have hr : (j.val + 1) % 2 = 0 := by omega
    norm_num [rightHalf, lensPhaseSign, hj, hr]

/-- The signed actual cosine slope points toward the integer maximum on both arms. -/
theorem lensSigned_radial_slope_nonpos (m : ℕ) (j : Fin (2 * m - 1)) (s : ℝ)
    (hs : s ∈ Ioo ((j.val : ℝ) + 1 / 2) ((j.val : ℝ) + 3 / 2)) :
    lensPhaseSign m j * (s - ((j.val : ℝ) + 1)) * deriv (cosineCoordinate m) s ≤ 0 := by
  have hphase := fullPhase_deriv_nonpos m s
  by_cases hc : s ≤ (j.val : ℝ) + 1
  · have hcell : s ∈ Icc ((leftHalf m j).val : ℝ) (((leftHalf m j).val : ℝ) + 1) := by
      simp only [leftHalf]
      constructor <;> linarith [hs.1]
    have hsin : 0 ≤ lensPhaseSign m j * Real.sin (fullPhase m s) := by
      simpa only [leftHalf, lensPhaseSign] using signed_sine_halfCell_nonneg m (leftHalf m j) s hcell
    have hd : 0 ≤ lensPhaseSign m j * deriv (cosineCoordinate m) s := by
      calc
        _ = (lensPhaseSign m j * Real.sin (fullPhase m s)) * (-deriv (fullPhase m) s) := by
          rw [cosineCoordinate_deriv_eq]
          ring
        _ ≥ 0 := mul_nonneg hsin (neg_nonneg.mpr hphase)
    calc
      _ = (s - ((j.val : ℝ) + 1)) * (lensPhaseSign m j * deriv (cosineCoordinate m) s) := by ring
      _ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) hd
  · have hcell : s ∈ Icc ((rightHalf m j).val : ℝ) (((rightHalf m j).val : ℝ) + 1) := by
      simp only [rightHalf, Nat.cast_add, Nat.cast_one]
      constructor <;> linarith [hs.2]
    have hsin : lensPhaseSign m j * Real.sin (fullPhase m s) ≤ 0 := by
      have he := signed_sine_halfCell_nonneg m (rightHalf m j) s hcell
      rw [rightHalf_parityFactor] at he
      linarith
    have hd : lensPhaseSign m j * deriv (cosineCoordinate m) s ≤ 0 := by
      calc
        _ = (lensPhaseSign m j * Real.sin (fullPhase m s)) * (-deriv (fullPhase m) s) := by
          rw [cosineCoordinate_deriv_eq]
          ring
        _ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hsin (neg_nonneg.mpr hphase)
    calc
      _ = (s - ((j.val : ℝ) + 1)) * (lensPhaseSign m j * deriv (cosineCoordinate m) s) := by ring
      _ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) hd

/-- Literal phase-graph radial frame determinant about the actual integer center. -/
def phaseRadialDet (m : ℕ) (j : Fin (2 * m - 1)) (s : ℝ) : ℝ :=
  (s - ((j.val : ℝ) + 1)) * deriv (cosineCoordinate m) s - cosineCoordinate m s

theorem lensSigned_phaseRadialDet_neg (m : ℕ) (j : Fin (2 * m - 1)) (s : ℝ)
    (hs : s ∈ Ioo ((j.val : ℝ) + 1 / 2) ((j.val : ℝ) + 3 / 2)) :
    lensPhaseSign m j * phaseRadialDet m j s < 0 := by
  have hd := lensSigned_radial_slope_nonpos m j s hs
  have hc := lensSigned_cosine_pos m j s hs
  dsimp [phaseRadialDet]
  nlinarith

theorem lensOrientation_capDirection_left (m : ℕ) (p : Fin 2) (j : Fin (2 * m - 1)) :
    lensOrientation m p j * capSourceDirection m (p, leftHalf m j) = -(2 * Real.pi) := by
  have hj : j.val % 2 = 0 ∨ j.val % 2 = 1 := by omega
  fin_cases p <;> rcases hj with hj | hj <;>
    norm_num [lensOrientation, capSourceDirection, leftHalf, hj]

theorem lensOrientation_capDirection_right (m : ℕ) (p : Fin 2) (j : Fin (2 * m - 1)) :
    lensOrientation m p j * capSourceDirection m (p, rightHalf m j) = 2 * Real.pi := by
  have hj : j.val % 2 = 0 ∨ j.val % 2 = 1 := by omega
  rcases hj with hj | hj
  · have hr : (j.val + 1) % 2 = 1 := by omega
    fin_cases p <;> norm_num [lensOrientation, capSourceDirection, rightHalf, hj, hr]
  · have hr : (j.val + 1) % 2 = 0 := by omega
    fin_cases p <;> norm_num [lensOrientation, capSourceDirection, rightHalf, hj, hr]

/-- Standard ordered x/y determinant, applied to actual centered points and tangents. -/
def radialFrame (u v : Plane) : ℝ := u 0 * v 1 - u 1 * v 0

def capLensRadialDet (m : ℕ) (hm : 0 < m) (p : Fin 2) (j : Fin (2 * m - 1)) (b : Fin 2) (t : ℝ) : ℝ :=
  radialFrame (capArc m (sourceSuccessor m (smallCycleDart m hm p j b)) t - lensCenter m p j)
    (deriv (capArc m (sourceSuccessor m (smallCycleDart m hm p j b))) t)

theorem capLensRadialDet_eq (m : ℕ) (hm : 0 < m) (p : Fin 2) (j : Fin (2 * m - 1)) (b : Fin 2) (t : ℝ) :
    capLensRadialDet m hm p j b t =
      capSourceDirection m (sourceSuccessor m (smallCycleDart m hm p j b)).1 *
        capRadialDet m (sourceSuccessor m (smallCycleDart m hm p j b)).1
          (capForIncoming m (sourceSuccessor m (smallCycleDart m hm p j b)).1 b)
          ((j.val : ℝ) + 1) (capSourceDirection m (sourceSuccessor m (smallCycleDart m hm p j b)).1 * t) := by
  have hp : (sourceSuccessor m (smallCycleDart m hm p j b)).1.1 = p := by
    rw [sourceSuccessor_smallCycleDart]
  have hb : (sourceSuccessor m (smallCycleDart m hm p j b)).2 = b := by
    rw [sourceSuccessor_smallCycleDart]
  rw [capLensRadialDet, (capArc_hasDerivAt m _ t).deriv]
  simp only [radialFrame, capRadialDet, capArc, orientedActualCap, lensCenter, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, hb, hp]
  ring

private theorem selected_cap_transverse_bound (m : ℕ) (q : CrossingIndex m) (t : ℝ)
    (ht : t ∈ Icc (-portalTime m q) (portalTime m q)) :
    |capSourceDirection m q * t| ≤ 3 * targetRadius m q.2 / 2 := by
  have ht' : |t| ≤ portalTime m q := abs_le.mpr ht
  rw [abs_mul]
  calc
    _ ≤ |capSourceDirection m q| * portalTime m q := mul_le_mul_of_nonneg_left ht' (abs_nonneg _)
    _ = 3 * targetRadius m q.2 / 2 := by
      simpa only [abs_mul, abs_of_pos (portalTime_pos m q)] using portalTime_scaled_abs m q

/-- Actual common source orientation on all compact selected cap pieces. -/
theorem lensOrientation_capRadialDet_pos (m : ℕ) (hm : 0 < m) (p : Fin 2)
    (j : Fin (2 * m - 1)) (b : Fin 2) (t : ℝ)
    (ht : t ∈ Icc (-portalTime m (sourceSuccessor m (smallCycleDart m hm p j b)).1)
      (portalTime m (sourceSuccessor m (smallCycleDart m hm p j b)).1)) :
    0 < lensOrientation m p j * capLensRadialDet m hm p j b t := by
  have hy := selected_cap_transverse_bound m (sourceSuccessor m (smallCycleDart m hm p j b)).1 t ht
  rw [capLensRadialDet_eq]
  by_cases he : p = b
  · rw [sourceSuccessor_smallCycleDart, ite_eq_left he] at hy ⊢
    rw [← mul_assoc, lensOrientation_capDirection_right]
    have hd : 0 < capRadialDet m (p, rightHalf m j) (capForIncoming m (p, rightHalf m j) b)
        ((j.val : ℝ) + 1) (capSourceDirection m (p, rightHalf m j) * t) := by
      have hh := capRadialDet_center_left_pos m (p, rightHalf m j)
        (capForIncoming m (p, rightHalf m j) b) (capSourceDirection m (p, rightHalf m j) * t) hy
      have hh' : 5 / 32 < capRadialDet m (p, rightHalf m j) (capForIncoming m (p, rightHalf m j) b)
          ((j.val : ℝ) + 1) (capSourceDirection m (p, rightHalf m j) * t) := by
        simpa only [rightHalf, Nat.cast_add, Nat.cast_one] using hh
      linarith
    exact mul_pos (by positivity) hd
  · rw [sourceSuccessor_smallCycleDart, ite_eq_right he] at hy ⊢
    rw [← mul_assoc, lensOrientation_capDirection_left]
    have hd : capRadialDet m (p, leftHalf m j) (capForIncoming m (p, leftHalf m j) b)
        ((j.val : ℝ) + 1) (capSourceDirection m (p, leftHalf m j) * t) < 0 := by
      have hh := capRadialDet_center_right_neg m (p, leftHalf m j)
        (capForIncoming m (p, leftHalf m j) b) (capSourceDirection m (p, leftHalf m j) * t) hy
      have hh' : capRadialDet m (p, leftHalf m j) (capForIncoming m (p, leftHalf m j) b)
          ((j.val : ℝ) + 1) (capSourceDirection m (p, leftHalf m j) * t) < -(5 / 32) := by
        simpa only [leftHalf] using hh
      linarith
    exact mul_pos_of_neg_of_neg (by linarith [Real.pi_pos]) hd

private theorem deriv_eq_on_closed_interval {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f g : ℝ → E) (a b : ℝ) (hab : a < b) (heq : EqOn f g (Icc a b))
    (t : ℝ) (ht : t ∈ Icc a b) (hf : DifferentiableAt ℝ f t) (hg : DifferentiableAt ℝ g t) :
    deriv f t = deriv g t := by
  have hd : HasDerivWithinAt g (deriv f t) (Icc a b) t :=
    hf.hasDerivAt.hasDerivWithinAt.congr_of_mem (fun u hu => (heq hu).symm) ht
  exact UniqueDiffWithinAt.eq_deriv (Icc a b) (uniqueDiffOn_Icc hab t ht) hd hg.hasDerivAt.hasDerivWithinAt

theorem lensOldParameter_smooth (m : ℕ) (hm : 0 < m) (p : Fin 2) (j : Fin (2 * m - 1)) (b : Fin 2) :
    ContDiff ℝ ∞ (lensOldParameter m hm p j b) :=
  (boxParameter_smooth m (physicalBoxTraversal p b)).comp
    (oldClock_smooth m (smallCycleDart m hm p j b))

theorem lensOldParameter_hasDerivAt (m : ℕ) (hm : 0 < m) (p : Fin 2)
    (j : Fin (2 * m - 1)) (b : Fin 2) (t : ℝ) :
    HasDerivAt (lensOldParameter m hm p j b)
      (boxOrientation (physicalBoxTraversal p b) * oldLength m (smallCycleDart m hm p j b)) t := by
  have hd := oldClock_hasDerivAt m (smallCycleDart m hm p j b) t
  simpa only [lensOldParameter, boxParameter, oldLength] using!
    ((hd.sub_const (boxStart m (physicalBoxTraversal p b))).const_mul
      (boxOrientation (physicalBoxTraversal p b))).add_const (boxPhaseStart m (physicalBoxTraversal p b))

/-- Literal box graph extension used to identify every genuine closed old-piece tangent. -/
def oldLensGraph (m : ℕ) (hm : 0 < m) (p : Fin 2) (j : Fin (2 * m - 1)) (b : Fin 2) (t : ℝ) : Plane :=
  ![physicalTranslation m p 0 + lensOldParameter m hm p j b t,
    physicalTranslation m p 1 + strandSign b * cosineCoordinate m (lensOldParameter m hm p j b t)]

theorem oldLensGraph_smooth (m : ℕ) (hm : 0 < m) (p : Fin 2) (j : Fin (2 * m - 1)) (b : Fin 2) :
    ContDiff ℝ ∞ (oldLensGraph m hm p j b) := by
  apply contDiff_pi.mpr
  intro a
  fin_cases a
  · exact contDiff_const.add (lensOldParameter_smooth m hm p j b)
  · exact contDiff_const.add (contDiff_const.mul
      ((cosineCoordinate_smooth m).comp (lensOldParameter_smooth m hm p j b)))

theorem oldLensGraph_hasDerivAt (m : ℕ) (hm : 0 < m) (p : Fin 2)
    (j : Fin (2 * m - 1)) (b : Fin 2) (t : ℝ) :
    HasDerivAt (oldLensGraph m hm p j b)
      ((boxOrientation (physicalBoxTraversal p b) * oldLength m (smallCycleDart m hm p j b)) •
        (![1, strandSign b * deriv (cosineCoordinate m) (lensOldParameter m hm p j b t)] : Plane)) t := by
  have hp := lensOldParameter_hasDerivAt m hm p j b t
  apply hasDerivAt_pi.mpr
  intro a
  fin_cases a
  · change HasDerivAt (fun u : ℝ => physicalTranslation m p 0 + lensOldParameter m hm p j b u)
      ((boxOrientation (physicalBoxTraversal p b) * oldLength m (smallCycleDart m hm p j b)) * 1) t
    simpa only [mul_one] using! hp.const_add (physicalTranslation m p 0)
  · change HasDerivAt (fun u : ℝ => physicalTranslation m p 1 + strandSign b * cosineCoordinate m (lensOldParameter m hm p j b u))
      ((boxOrientation (physicalBoxTraversal p b) * oldLength m (smallCycleDart m hm p j b)) *
        (strandSign b * deriv (cosineCoordinate m) (lensOldParameter m hm p j b t))) t
    have hc := ((cosineCoordinate_smooth m).differentiable (by simp) (lensOldParameter m hm p j b t)).hasDerivAt
    convert ((hc.comp t hp).const_mul (strandSign b)).const_add (physicalTranslation m p 1) using 1
    · rfl
    · ring

/-- Actual ordinary derivative also at both closed source endpoints, via interval uniqueness. -/
theorem oldLensArc_deriv (m : ℕ) (hm : 0 < m) (p : Fin 2)
    (j : Fin (2 * m - 1)) (b : Fin 2) (t : ℝ) (ht : t ∈ Icc 0 1) :
    deriv (oldArc m (smallCycleDart m hm p j b)) t =
      (boxOrientation (physicalBoxTraversal p b) * oldLength m (smallCycleDart m hm p j b)) •
        (![1, strandSign b * deriv (cosineCoordinate m) (lensOldParameter m hm p j b t)] : Plane) := by
  have heq : EqOn (oldArc m (smallCycleDart m hm p j b)) (oldLensGraph m hm p j b) (Icc 0 1) := by
    intro u hu
    exact oldLensArc_formula m hm p j b u hu
  rw [deriv_eq_on_closed_interval _ _ 0 1 (by norm_num) heq t ht
    ((oldArc_smooth m _).differentiable (by simp) t)
    ((oldLensGraph_smooth m hm p j b).differentiable (by simp) t)]
  exact (oldLensGraph_hasDerivAt m hm p j b t).deriv

def oldLensRadialDet (m : ℕ) (hm : 0 < m) (p : Fin 2) (j : Fin (2 * m - 1)) (b : Fin 2) (t : ℝ) : ℝ :=
  radialFrame (oldArc m (smallCycleDart m hm p j b) t - lensCenter m p j)
    (deriv (oldArc m (smallCycleDart m hm p j b)) t)

theorem oldLensRadialDet_eq (m : ℕ) (hm : 0 < m) (p : Fin 2)
    (j : Fin (2 * m - 1)) (b : Fin 2) (t : ℝ) (ht : t ∈ Icc 0 1) :
    oldLensRadialDet m hm p j b t =
      boxOrientation (physicalBoxTraversal p b) * oldLength m (smallCycleDart m hm p j b) * strandSign b *
        phaseRadialDet m j (lensOldParameter m hm p j b t) := by
  rw [oldLensRadialDet, oldLensArc_formula m hm p j b t ht, oldLensArc_deriv m hm p j b t ht]
  simp only [radialFrame, lensCenter, phaseRadialDet, cosineCoordinate, Pi.sub_apply, Pi.smul_apply,
    smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

private theorem orientation_box_strand (m : ℕ) (p : Fin 2) (j : Fin (2 * m - 1)) (b : Fin 2) :
    lensOrientation m p j * boxOrientation (physicalBoxTraversal p b) * strandSign b = -lensPhaseSign m j := by
  fin_cases p <;> fin_cases b <;>
    norm_num [lensOrientation, boxOrientation, physicalBoxTraversal, strandSign, lensPhaseSign]

/-- Actual common source orientation on the full closed old pieces, including midpoint flatness. -/
theorem lensOrientation_oldRadialDet_pos (m : ℕ) (hm : 0 < m) (p : Fin 2)
    (j : Fin (2 * m - 1)) (b : Fin 2) (t : ℝ) (ht : t ∈ Icc 0 1) :
    0 < lensOrientation m p j * oldLensRadialDet m hm p j b t := by
  have hd := lensSigned_phaseRadialDet_neg m j (lensOldParameter m hm p j b t)
    (lensOldParameter_bounds m hm p j b t ht)
  have hl := oldLength_pos m (smallCycleDart m hm p j b)
  rw [oldLensRadialDet_eq m hm p j b t ht]
  have he : lensOrientation m p j *
      (boxOrientation (physicalBoxTraversal p b) * oldLength m (smallCycleDart m hm p j b) * strandSign b *
        phaseRadialDet m j (lensOldParameter m hm p j b t)) =
      oldLength m (smallCycleDart m hm p j b) *
        (-(lensPhaseSign m j * phaseRadialDet m j (lensOldParameter m hm p j b t))) := by
    calc
      _ = (lensOrientation m p j * boxOrientation (physicalBoxTraversal p b) * strandSign b) *
        oldLength m (smallCycleDart m hm p j b) * phaseRadialDet m j (lensOldParameter m hm p j b t) := by ring
      _ = _ := by rw [orientation_box_strand]; ring
  rw [he]
  exact mul_pos hl (neg_pos.mpr hd)

theorem radialFrame_smul_right (u v : Plane) (a : ℝ) : radialFrame u (a • v) = a * radialFrame u v := by
  simp only [radialFrame, Pi.smul_apply, smul_eq_mul]
  ring

/-- The canonical actual Euclidean-to-Pi coordinates, without any speed computation in Pi norm. -/
def planeCoordinateMap : EuclideanPlane →L[ℝ] Plane :=
  (EuclideanSpace.equiv (𝕜 := ℝ) (ι := Fin 2)).toContinuousLinearMap

def normalizedOldPlaneArc (m : ℕ) (d : CrossingDart m) : ℝ → Plane := planeCoordinateMap ∘ normalizedOldArc m d

def normalizedCapPlaneArc (m : ℕ) (e : CrossingDart m) : ℝ → Plane := planeCoordinateMap ∘ normalizedCapArc m e

theorem normalizedOldPlaneArc_eq (m : ℕ) (d : CrossingDart m) (s : ℝ) :
    normalizedOldPlaneArc m d s = oldArc m d ((oldArcClock m d).symm s) :=
  normalizedOldArc_coordinates m d s

theorem normalizedCapPlaneArc_eq (m : ℕ) (e : CrossingDart m) (s : ℝ) :
    normalizedCapPlaneArc m e s = capArc m e ((capArcClock m e).symm s) :=
  normalizedCapArc_coordinates m e s

theorem oldArcClock_symm_deriv_pos (m : ℕ) (d : CrossingDart m) (s : ℝ) :
    0 < deriv ((oldArcClock m d).symm : ℝ → ℝ) s :=
  RegularArcClock.arcClock_symm_deriv_pos (oldEuclideanArc m d) (oldEuclideanArc_smooth m d)
    0 1 (oldEuclideanArc_regular m d) s

theorem capArcClock_symm_deriv_pos (m : ℕ) (e : CrossingDart m) (s : ℝ) :
    0 < deriv ((capArcClock m e).symm : ℝ → ℝ) s :=
  RegularArcClock.arcClock_symm_deriv_pos (capEuclideanArc m e) (capEuclideanArc_smooth m e)
    (-portalTime m e.1) (portalTime m e.1) (capEuclideanArc_regular m e) s

theorem normalizedOldPlaneArc_hasDerivAt (m : ℕ) (d : CrossingDart m) (s : ℝ) :
    HasDerivAt (normalizedOldPlaneArc m d)
      (deriv ((oldArcClock m d).symm : ℝ → ℝ) s • deriv (oldArc m d) ((oldArcClock m d).symm s)) s := by
  have heq : normalizedOldPlaneArc m d = oldArc m d ∘ (oldArcClock m d).symm :=
    funext (normalizedOldPlaneArc_eq m d)
  rw [heq]
  exact ((oldArc_smooth m d).differentiable (by simp) ((oldArcClock m d).symm s)).hasDerivAt.scomp s
    (((oldArcClock m d).symm.contMDiff.contDiff.differentiable (by simp) s).hasDerivAt)

theorem normalizedCapPlaneArc_hasDerivAt (m : ℕ) (e : CrossingDart m) (s : ℝ) :
    HasDerivAt (normalizedCapPlaneArc m e)
      (deriv ((capArcClock m e).symm : ℝ → ℝ) s • deriv (capArc m e) ((capArcClock m e).symm s)) s := by
  have heq : normalizedCapPlaneArc m e = capArc m e ∘ (capArcClock m e).symm :=
    funext (normalizedCapPlaneArc_eq m e)
  rw [heq]
  exact ((capArc_smooth m e).differentiable (by simp) ((capArcClock m e).symm s)).hasDerivAt.scomp s
    (((capArcClock m e).symm.contMDiff.contDiff.differentiable (by simp) s).hasDerivAt)

theorem normalizedOldPlaneArc_deriv (m : ℕ) (d : CrossingDart m) (s : ℝ) :
    deriv (normalizedOldPlaneArc m d) s = planeCoordinateMap (deriv (normalizedOldArc m d) s) :=
  (planeCoordinateMap.hasFDerivAt.comp_hasDerivAt s
    (((normalizedOldArc_smooth m d).differentiable (by simp) s).hasDerivAt)).deriv

theorem normalizedCapPlaneArc_deriv (m : ℕ) (e : CrossingDart m) (s : ℝ) :
    deriv (normalizedCapPlaneArc m e) s = planeCoordinateMap (deriv (normalizedCapArc m e) s) :=
  (planeCoordinateMap.hasFDerivAt.comp_hasDerivAt s
    (((normalizedCapArc_smooth m e).differentiable (by simp) s).hasDerivAt)).deriv

/-- True arclength normalization preserves the actual signed radial determinant on old pieces. -/
theorem normalizedOldPlaneArc_radial_pos (m : ℕ) (hm : 0 < m) (p : Fin 2)
    (j : Fin (2 * m - 1)) (b : Fin 2) (s : ℝ)
    (hs : s ∈ Icc 0 (oldArcLength m (smallCycleDart m hm p j b))) :
    0 < lensOrientation m p j * radialFrame
      (normalizedOldPlaneArc m (smallCycleDart m hm p j b) s - lensCenter m p j)
      (deriv (normalizedOldPlaneArc m (smallCycleDart m hm p j b)) s) := by
  have ht := oldArcClock_symm_mem m (smallCycleDart m hm p j b) s hs
  have hraw := lensOrientation_oldRadialDet_pos m hm p j b _ ht
  have hclock := oldArcClock_symm_deriv_pos m (smallCycleDart m hm p j b) s
  rw [normalizedOldPlaneArc_eq, (normalizedOldPlaneArc_hasDerivAt m _ s).deriv, radialFrame_smul_right]
  simpa only [oldLensRadialDet, mul_left_comm] using mul_pos hclock hraw

/-- True arclength normalization preserves the actual signed radial determinant on cap pieces. -/
theorem normalizedCapPlaneArc_radial_pos (m : ℕ) (hm : 0 < m) (p : Fin 2)
    (j : Fin (2 * m - 1)) (b : Fin 2) (s : ℝ)
    (hs : s ∈ Icc 0 (capArcLength m (sourceSuccessor m (smallCycleDart m hm p j b)))) :
    0 < lensOrientation m p j * radialFrame
      (normalizedCapPlaneArc m (sourceSuccessor m (smallCycleDart m hm p j b)) s - lensCenter m p j)
      (deriv (normalizedCapPlaneArc m (sourceSuccessor m (smallCycleDart m hm p j b))) s) := by
  have ht := capArcClock_symm_mem m (sourceSuccessor m (smallCycleDart m hm p j b)) s hs
  have hraw := lensOrientation_capRadialDet_pos m hm p j b _ ht
  have hclock := capArcClock_symm_deriv_pos m (sourceSuccessor m (smallCycleDart m hm p j b)) s
  rw [normalizedCapPlaneArc_eq, (normalizedCapPlaneArc_hasDerivAt m _ s).deriv, radialFrame_smul_right]
  simpa only [capLensRadialDet, mul_left_comm] using mul_pos hclock hraw

/-- Every actual Fin4 arclength piece has the same proved radial source orientation. -/
theorem smallCircleData_arc_radial_pos (m : ℕ) (hm : 0 < m) (p : Fin 2)
    (j : Fin (2 * m - 1)) (i : Fin 4) (s : ℝ) (hs : s ∈ Icc 0 ((smallCircleData m hm p j).length i)) :
    0 < lensOrientation m p j * radialFrame
      (planeCoordinateMap ((smallCircleData m hm p j).arc i s) - lensCenter m p j)
      (planeCoordinateMap (deriv ((smallCircleData m hm p j).arc i) s)) := by
  fin_cases i
  · change s ∈ Icc 0 (oldArcLength m (smallCycleDart m hm p j 0)) at hs
    change 0 < lensOrientation m p j * radialFrame
      (normalizedOldPlaneArc m (smallCycleDart m hm p j 0) s - lensCenter m p j)
      (planeCoordinateMap (deriv (normalizedOldArc m (smallCycleDart m hm p j 0)) s))
    rw [← normalizedOldPlaneArc_deriv]
    exact normalizedOldPlaneArc_radial_pos m hm p j 0 s hs
  · change s ∈ Icc 0 (capArcLength m (sourceSuccessor m (smallCycleDart m hm p j 0))) at hs
    change 0 < lensOrientation m p j * radialFrame
      (normalizedCapPlaneArc m (sourceSuccessor m (smallCycleDart m hm p j 0)) s - lensCenter m p j)
      (planeCoordinateMap (deriv (normalizedCapArc m (sourceSuccessor m (smallCycleDart m hm p j 0))) s))
    rw [← normalizedCapPlaneArc_deriv]
    exact normalizedCapPlaneArc_radial_pos m hm p j 0 s hs
  · change s ∈ Icc 0 (oldArcLength m (smallCycleDart m hm p j 1)) at hs
    change 0 < lensOrientation m p j * radialFrame
      (normalizedOldPlaneArc m (smallCycleDart m hm p j 1) s - lensCenter m p j)
      (planeCoordinateMap (deriv (normalizedOldArc m (smallCycleDart m hm p j 1)) s))
    rw [← normalizedOldPlaneArc_deriv]
    exact normalizedOldPlaneArc_radial_pos m hm p j 1 s hs
  · change s ∈ Icc 0 (capArcLength m (sourceSuccessor m (smallCycleDart m hm p j 1))) at hs
    change 0 < lensOrientation m p j * radialFrame
      (normalizedCapPlaneArc m (sourceSuccessor m (smallCycleDart m hm p j 1)) s - lensCenter m p j)
      (planeCoordinateMap (deriv (normalizedCapArc m (sourceSuccessor m (smallCycleDart m hm p j 1))) s))
    rw [← normalizedCapPlaneArc_deriv]
    exact normalizedCapPlaneArc_radial_pos m hm p j 1 s hs

/-- Literal planar coordinates of the already constructed actual periodic little circle. -/
def lensPeriodicPlane (m : ℕ) (hm : 0 < m) (p : Fin 2) (j : Fin (2 * m - 1)) : ℝ → Plane :=
  planeCoordinateMap ∘ (smallCircleData m hm p j).periodicCurve

theorem lensPeriodicPlane_smooth (m : ℕ) (hm : 0 < m) (p : Fin 2) (j : Fin (2 * m - 1)) :
    ContDiff ℝ ∞ (lensPeriodicPlane m hm p j) :=
  planeCoordinateMap.contDiff.comp (smallCircleData m hm p j).periodicCurve_smooth

theorem lensPeriodicPlane_hasDerivAt (m : ℕ) (hm : 0 < m) (p : Fin 2)
    (j : Fin (2 * m - 1)) (t : ℝ) :
    HasDerivAt (lensPeriodicPlane m hm p j)
      (planeCoordinateMap (deriv (smallCircleData m hm p j).periodicCurve t)) t :=
  planeCoordinateMap.hasFDerivAt.comp_hasDerivAt t
    (((smallCircleData m hm p j).periodicCurve_smooth.differentiable (by simp) t).hasDerivAt)

theorem lensPeriodicPlane_deriv (m : ℕ) (hm : 0 < m) (p : Fin 2)
    (j : Fin (2 * m - 1)) (t : ℝ) :
    deriv (lensPeriodicPlane m hm p j) t = planeCoordinateMap (deriv (smallCircleData m hm p j).periodicCurve t) :=
  (lensPeriodicPlane_hasDerivAt m hm p j t).deriv

/-- Actual radial orientation on the full periodic source, including every gluing seam and wrap. -/
theorem lensPeriodicPlane_radial_pos (m : ℕ) (hm : 0 < m) (p : Fin 2)
    (j : Fin (2 * m - 1)) (t : ℝ) :
    0 < lensOrientation m p j * radialFrame
      (lensPeriodicPlane m hm p j t - lensCenter m p j) (deriv (lensPeriodicPlane m hm p j) t) := by
  let D := smallCircleData m hm p j
  let r := toIcoMod D.period_pos 0 t
  have hr : r ∈ Ico 0 D.period := by
    simpa only [r, zero_add] using toIcoMod_mem_Ico D.period_pos 0 t
  obtain ⟨i, hi⟩ := D.clock_cover r hr
  have hb := hi.2
  rw [D.clock_succ, D.lengthAt_eq i.val i.isLt] at hb
  have hs : r - D.clock i.val ∈ Icc 0 (D.length i) := by
    constructor <;> linarith [hi.1]
  have hval : D.periodicCurve t = D.arc i (r - D.clock i.val) := by
    change D.rawCurve r = _
    calc
      D.rawCurve r = D.rawCurve (D.clock i.val + (r - D.clock i.val)) := congrArg D.rawCurve (by ring)
      _ = _ := D.rawCurve_arc i _ hs
  obtain ⟨δ, hδ, hseam⟩ := D.rawCurve_seam
  have hder : deriv D.periodicCurve t = deriv (D.arc i) (r - D.clock i.val) := by
    change deriv (PeriodicCircleCurve.periodize D.period_pos D.rawCurve) t = _
    rw [PeriodicCircleCurve.periodize_deriv D.period_pos D.rawCurve_smooth hδ hseam]
    exact (D.rawCurve_hasDerivAt i r hi).deriv
  rw [lensPeriodicPlane_deriv]
  change 0 < lensOrientation m p j * radialFrame
    (planeCoordinateMap (D.periodicCurve t) - lensCenter m p j)
    (planeCoordinateMap (deriv D.periodicCurve t))
  rw [hval, hder]
  exact smallCircleData_arc_radial_pos m hm p j i _ hs

/-- Actual standard x/y complex coordinates as a continuous linear map. -/
def complexCoordinateMap : Plane →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp (ContinuousLinearMap.proj 0 : Plane →L[ℝ] ℝ) +
    (ContinuousLinearMap.proj 1 : Plane →L[ℝ] ℝ).smulRight Complex.I

@[simp] theorem complexCoordinateMap_apply (x : Plane) :
    complexCoordinateMap x = (⟨x 0, x 1⟩ : ℂ) := by
  apply Complex.ext <;> simp [complexCoordinateMap]

def lensClockScale (m : ℕ) (hm : 0 < m) (p : Fin 2) (j : Fin (2 * m - 1)) : ℝ :=
  (smallCircleData m hm p j).period / (2 * Real.pi)

theorem lensClockScale_pos (m : ℕ) (hm : 0 < m) (p : Fin 2) (j : Fin (2 * m - 1)) :
    0 < lensClockScale m hm p j :=
  div_pos (smallCircleData m hm p j).period_pos (mul_pos (by norm_num) Real.pi_pos)

/-- Literal current native Circle evaluated at its genuine total arclength clock. -/
theorem lensCircle_scaled_exp (m : ℕ) (hm : 0 < m) (p : Fin 2) (j : Fin (2 * m - 1)) (t : ℝ) :
    actualSeifertCircle m hm (some (p, j))
      (Circle.exp (2 * Real.pi / (smallCircleData m hm p j).period * t)) = lensPeriodicPlane m hm p j t := by
  change planeCoordinatesDiffeomorph ((smallCircleData m hm p j).circleCurve
    (Circle.exp (2 * Real.pi / (smallCircleData m hm p j).period * t))) =
      planeCoordinateMap ((smallCircleData m hm p j).periodicCurve t)
  rw [(smallCircleData m hm p j).circleCurve_scaled_exp]
  rfl

theorem lensCircle_exp_eq (m : ℕ) (hm : 0 < m) (p : Fin 2) (j : Fin (2 * m - 1)) (θ : ℝ) :
    actualSeifertCircle m hm (some (p, j)) (Circle.exp θ) =
      lensPeriodicPlane m hm p j (lensClockScale m hm p j * θ) := by
  have hclock : 2 * Real.pi / (smallCircleData m hm p j).period * (lensClockScale m hm p j * θ) = θ := by
    dsimp [lensClockScale]
    field_simp [(smallCircleData m hm p j).period_pos.ne', Real.pi_ne_zero]
  have he := lensCircle_scaled_exp m hm p j (lensClockScale m hm p j * θ)
  rwa [hclock] at he

theorem lensComplexCurve_exp_eq (m : ℕ) (hm : 0 < m) (p : Fin 2) (j : Fin (2 * m - 1)) (θ : ℝ) :
    lensComplexCurve m hm p j (Circle.exp θ) = complexCoordinateMap
      (lensPeriodicPlane m hm p j (lensClockScale m hm p j * θ) - lensCenter m p j) := by
  rw [complexCoordinateMap_apply]
  change (⟨actualSeifertCircle m hm (some (p, j)) (Circle.exp θ) 0 - lensCenter m p j 0,
    actualSeifertCircle m hm (some (p, j)) (Circle.exp θ) 1 - lensCenter m p j 1⟩ : ℂ) = _
  rw [lensCircle_exp_eq]
  rfl

/-- Actual angular derivative, derived from the literal periodic curve and actual positive clock. -/
theorem lensComplexCurve_angular_hasDerivAt (m : ℕ) (hm : 0 < m) (p : Fin 2)
    (j : Fin (2 * m - 1)) (θ : ℝ) :
    HasDerivAt (fun t => lensComplexCurve m hm p j (Circle.exp t))
      (complexCoordinateMap (lensClockScale m hm p j •
        deriv (lensPeriodicPlane m hm p j) (lensClockScale m hm p j * θ))) θ := by
  have heq : (fun t => lensComplexCurve m hm p j (Circle.exp t)) = complexCoordinateMap ∘
      (fun t => lensPeriodicPlane m hm p j (lensClockScale m hm p j * t) - lensCenter m p j) :=
    funext (lensComplexCurve_exp_eq m hm p j)
  rw [heq]
  have hd := ((lensPeriodicPlane_smooth m hm p j).differentiable (by simp)
    (lensClockScale m hm p j * θ)).hasDerivAt
  have hc : HasDerivAt (fun t : ℝ => lensClockScale m hm p j * t) (lensClockScale m hm p j) θ := by
    let C : ℝ →L[ℝ] ℝ := lensClockScale m hm p j • ContinuousLinearMap.id ℝ ℝ
    simpa only [C, smul_apply, ContinuousLinearMap.id_apply, Pi.smul_apply,
      smul_eq_mul, mul_one] using! (C.hasDerivAt (x := θ))
  exact complexCoordinateMap.hasFDerivAt.comp_hasDerivAt θ
    ((hd.scomp θ hc).sub_const (lensCenter m p j))

/-- Literal raw x/y angular determinant, with its actual positive arclength factor. -/
theorem lensAngularDet_eq (m : ℕ) (hm : 0 < m) (p : Fin 2) (j : Fin (2 * m - 1)) (θ : ℝ) :
    CircleRadialDirectionDiffeomorph.angularDet (lensComplexCurve m hm p j) θ =
      lensClockScale m hm p j * radialFrame
        (lensPeriodicPlane m hm p j (lensClockScale m hm p j * θ) - lensCenter m p j)
        (deriv (lensPeriodicPlane m hm p j) (lensClockScale m hm p j * θ)) := by
  rw [CircleRadialDirectionDiffeomorph.angularDet, (lensComplexCurve_angular_hasDerivAt m hm p j θ).deriv,
    lensComplexCurve_exp_eq, complexCoordinateMap_apply, complexCoordinateMap_apply]
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, radialFrame]
  ring

/-- Exact actual source orientation at every native Circle angle; no degree or writhe convention is input. -/
theorem lensOrientation_angularDet_pos (m : ℕ) (hm : 0 < m) (p : Fin 2)
    (j : Fin (2 * m - 1)) (θ : ℝ) :
    0 < lensOrientation m p j * CircleRadialDirectionDiffeomorph.angularDet (lensComplexCurve m hm p j) θ := by
  rw [lensAngularDet_eq]
  simpa only [mul_left_comm] using mul_pos (lensClockScale_pos m hm p j)
    (lensPeriodicPlane_radial_pos m hm p j (lensClockScale m hm p j * θ))

theorem lensAngularDet_ne_zero (m : ℕ) (hm : 0 < m) (p : Fin 2)
    (j : Fin (2 * m - 1)) (θ : ℝ) :
    CircleRadialDirectionDiffeomorph.angularDet (lensComplexCurve m hm p j) θ ≠ 0 := by
  intro he
  have hp := lensOrientation_angularDet_pos m hm p j θ
  rw [he, mul_zero] at hp
  linarith

theorem lensComplexCurve_ne_zero (m : ℕ) (hm : 0 < m) (p : Fin 2) (j : Fin (2 * m - 1)) (z : Circle) :
    lensComplexCurve m hm p j z ≠ 0 := by
  obtain ⟨θ, rfl⟩ := Circle.exp_surjective z
  intro he
  apply lensAngularDet_ne_zero m hm p j θ
  simp [CircleRadialDirectionDiffeomorph.angularDet, he]

/-- Genuine native direction diffeomorphism of the actual frozen little Seifert circle. -/
def lensDirection (m : ℕ) (hm : 0 < m) (p : Fin 2) (j : Fin (2 * m - 1)) : Circle ≃ₘ⟮𝓡 1, 𝓡 1⟯ Circle :=
  CircleRadialDirectionDiffeomorph.directionDiffeomorph (lensComplexCurve m hm p j)
    (lensComplexCurve_contMDiff m hm p j) (lensComplexCurve_ne_zero m hm p j)
    (lensAngularDet_ne_zero m hm p j) (lensComplexCurve_unique_positiveRay m hm p j)

@[simp] theorem lensDirection_coe_apply (m : ℕ) (hm : 0 < m) (p : Fin 2)
    (j : Fin (2 * m - 1)) (z : Circle) :
    (lensDirection m hm p j z : ℂ) = lensComplexCurve m hm p j z / (‖lensComplexCurve m hm p j z‖ : ℂ) :=
  CircleRadialDirectionDiffeomorph.directionDiffeomorph_coe_apply _ _ _ _ _ z

/-- Literal radius in the actual inverse direction coordinates. -/
def lensRadius (m : ℕ) (hm : 0 < m) (p : Fin 2) (j : Fin (2 * m - 1)) : Circle → ℝ :=
  CircleRadialDirectionDiffeomorph.radius (lensComplexCurve m hm p j)
    (lensComplexCurve_contMDiff m hm p j) (lensComplexCurve_ne_zero m hm p j)
    (lensAngularDet_ne_zero m hm p j) (lensComplexCurve_unique_positiveRay m hm p j)

theorem lensRadius_apply (m : ℕ) (hm : 0 < m) (p : Fin 2) (j : Fin (2 * m - 1)) (z : Circle) :
    lensRadius m hm p j z = ‖lensComplexCurve m hm p j ((lensDirection m hm p j).symm z)‖ := rfl

theorem lensRadius_positive (m : ℕ) (hm : 0 < m) (p : Fin 2) (j : Fin (2 * m - 1)) (z : Circle) :
    0 < lensRadius m hm p j z :=
  CircleRadialDirectionDiffeomorph.radius_positive _ _ _ _ _ z

theorem lensRadius_contMDiff (m : ℕ) (hm : 0 < m) (p : Fin 2) (j : Fin (2 * m - 1)) :
    ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ (lensRadius m hm p j) :=
  CircleRadialDirectionDiffeomorph.radius_contMDiff _ _ _ _ _

theorem lensComplexCurve_reconstruction (m : ℕ) (hm : 0 < m) (p : Fin 2)
    (j : Fin (2 * m - 1)) (z : Circle) :
    lensComplexCurve m hm p j ((lensDirection m hm p j).symm z) =
      (lensRadius m hm p j z : ℂ) * (z : ℂ) :=
  CircleRadialDirectionDiffeomorph.curve_reconstruction _ _ _ _ _ z

/-- Literal pointwise boundary matching of the actual current Circle in actual radial coordinates. -/
theorem actualLensCircle_radius_formula (m : ℕ) (hm : 0 < m) (p : Fin 2)
    (j : Fin (2 * m - 1)) (z : Circle) :
    actualSeifertCircle m hm (some (p, j)) ((lensDirection m hm p j).symm z) =
      ![lensCenter m p j 0 + lensRadius m hm p j z * (z : ℂ).re,
        lensCenter m p j 1 + lensRadius m hm p j z * (z : ℂ).im] := by
  have he := lensComplexCurve_reconstruction m hm p j z
  have hr : actualSeifertCircle m hm (some (p, j)) ((lensDirection m hm p j).symm z) 0 - lensCenter m p j 0 =
      lensRadius m hm p j z * (z : ℂ).re := by
    simpa only [lensComplexCurve, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero] using congrArg Complex.re he
  have hi : actualSeifertCircle m hm (some (p, j)) ((lensDirection m hm p j).symm z) 1 - lensCenter m p j 1 =
      lensRadius m hm p j z * (z : ℂ).im := by
    simpa only [lensComplexCurve, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, add_zero] using congrArg Complex.im he
  ext a
  fin_cases a
  · change actualSeifertCircle m hm (some (p, j)) ((lensDirection m hm p j).symm z) 0 =
      lensCenter m p j 0 + lensRadius m hm p j z * (z : ℂ).re
    linarith
  · change actualSeifertCircle m hm (some (p, j)) ((lensDirection m hm p j).symm z) 1 =
      lensCenter m p j 1 + lensRadius m hm p j z * (z : ℂ).im
    linarith

/-- The actual incoming cap sheet faces the interval between the lens's two roots. -/
theorem lensCapSheet_sign (m : ℕ) (hm : 0 < m) (p : Fin 2)
    (j : Fin (2 * m - 1)) (b : Fin 2) :
    strandSign (capForIncoming m (sourceSuccessor m (smallCycleDart m hm p j b)).1 b) =
      lensPhaseSign m j := by
  rw [sourceSuccessor_smallCycleDart]
  have hj : j.val % 2 = 0 ∨ j.val % 2 = 1 := by omega
  rcases hj with hj | hj
  · have hr : (j.val + 1) % 2 = 1 := by omega
    fin_cases p <;> fin_cases b <;>
      norm_num [capForIncoming, capSourceDirection, leftHalf, rightHalf, lensPhaseSign, hj, hr] <;>
      split_ifs with hd <;> norm_num [strandSign, Fin.rev] <;> exfalso <;> nlinarith [Real.pi_pos]
  · have hr : (j.val + 1) % 2 = 0 := by omega
    fin_cases p <;> fin_cases b <;>
      norm_num [capForIncoming, capSourceDirection, leftHalf, rightHalf, lensPhaseSign, hj, hr] <;>
      split_ifs with hd <;> norm_num [strandSign, Fin.rev] <;> exfalso <;> nlinarith [Real.pi_pos]

/-- Literal axial phase parameter of a selected actual lens cap. -/
def lensCapParameter (m : ℕ) (hm : 0 < m) (p : Fin 2) (j : Fin (2 * m - 1))
    (b : Fin 2) (t : ℝ) : ℝ :=
  let e := sourceSuccessor m (smallCycleDart m hm p j b)
  actualInverse m e.1.2 (actualCapArgument m e.1 (capForIncoming m e.1 b) (capSourceDirection m e.1 * t))

/-- Every selected cap stays strictly between the two actual root planes. -/
theorem lensCapParameter_bounds (m : ℕ) (hm : 0 < m) (p : Fin 2)
    (j : Fin (2 * m - 1)) (b : Fin 2) (t : ℝ)
    (ht : t ∈ Icc (-portalTime m (sourceSuccessor m (smallCycleDart m hm p j b)).1)
      (portalTime m (sourceSuccessor m (smallCycleDart m hm p j b)).1)) :
    lensCapParameter m hm p j b t ∈ Ioo ((j.val : ℝ) + 1 / 2) ((j.val : ℝ) + 3 / 2) := by
  let e := sourceSuccessor m (smallCycleDart m hm p j b)
  let y := capSourceDirection m e.1 * t
  let x := actualCapArgument m e.1 (capForIncoming m e.1 b) y
  have hy : |y| < 2 * targetRadius m e.1.2 := capArc_window m e t ht
  have hx : |x| < 4 * targetRadius m e.1.2 := actualCapArgument_strict_small m e.1 _ y hy
  have hx0 : x ≠ 0 := actualCapArgument_ne_zero m e.1 _ y
  have hprod := actualInverse_sub_root_product_pos m e.1.2 x hx hx0
  have hquarter := cosineChart_source_range m e.1.2 (actualInverse_mem_source m e.1.2 x)
  have hgap : 0 < capGap (targetRadius m e.1.2) (targetRadius m e.1.2 / 2) y :=
    capGap_pos _ _ (by linarith [targetRadius_pos m e.1.2]) y
  have hsign := lensCapSheet_sign m hm p j b
  have hsquare := lensPhaseSign_sq m j
  have hcoeff : cosineSlope m e.1.2 * x =
      (if p = b then -(2 * Real.pi) else 2 * Real.pi) *
        capGap (targetRadius m e.1.2) (targetRadius m e.1.2 / 2) y := by
    dsimp only [x]
    rw [actualCapArgument, hsign]
    by_cases he : p = b
    · simp only [e, sourceSuccessor_smallCycleDart, he, ite_true, cosineSlope, rightHalf_parityFactor]
      calc
        _ = -(2 * Real.pi) * lensPhaseSign m j ^ 2 *
          capGap (targetRadius m (rightHalf m j)) (targetRadius m (rightHalf m j) / 2) y := by ring
        _ = _ := by rw [hsquare]; ring
    · simp only [e, sourceSuccessor_smallCycleDart, he, ite_false, cosineSlope, leftHalf]
      change (2 * Real.pi * lensPhaseSign m j) * (lensPhaseSign m j * _) = _
      calc
        _ = (2 * Real.pi) * lensPhaseSign m j ^ 2 *
          capGap (targetRadius m (leftHalf m j)) (targetRadius m (leftHalf m j) / 2) y := by
          simp only [leftHalf]
          ring
        _ = _ := by rw [hsquare]; simp only [leftHalf]; ring
  have hprod' : 0 < (actualInverse m e.1.2 x - rootParameter m e.1.2) *
      (cosineSlope m e.1.2 * x) := by nlinarith [hprod]
  change actualInverse m e.1.2 x ∈ Ioo _ _
  by_cases he : p = b
  · have hc : cosineSlope m e.1.2 * x < 0 := by
      rw [hcoeff, ite_eq_left he]
      exact mul_neg_of_neg_of_pos (by nlinarith [Real.pi_pos]) hgap
    have hd : actualInverse m e.1.2 x < rootParameter m e.1.2 := by
      rcases mul_pos_iff.mp hprod' with hh | hh
      · exact (not_lt_of_ge hc.le hh.2).elim
      · linarith [hh.1]
    simp only [e, sourceSuccessor_smallCycleDart, he, ite_true, rootParameter, rightHalf,
      Nat.cast_add, Nat.cast_one] at hquarter hd
    simp only [e, sourceSuccessor_smallCycleDart, he, ite_true, rightHalf]
    constructor <;> linarith [hquarter.1, hquarter.2]
  · have hc : 0 < cosineSlope m e.1.2 * x := by
      rw [hcoeff, ite_eq_right he]
      exact mul_pos (by positivity) hgap
    have hd : rootParameter m e.1.2 < actualInverse m e.1.2 x := by
      rcases mul_pos_iff.mp hprod' with hh | hh
      · linarith [hh.1]
      · exact (not_lt_of_ge hc.le hh.2).elim
    simp only [e, sourceSuccessor_smallCycleDart, he, ite_false, rootParameter, leftHalf] at hquarter hd
    simp only [e, sourceSuccessor_smallCycleDart, he, ite_false, leftHalf]
    constructor <;> linarith [hquarter.1, hquarter.2]

/-- Closed old lens pieces lie in the literal open slab between adjacent crossings. -/
theorem oldLensArc_axial_bounds (m : ℕ) (hm : 0 < m) (p : Fin 2)
    (j : Fin (2 * m - 1)) (b : Fin 2) (t : ℝ) (ht : t ∈ Icc 0 1) :
    oldArc m (smallCycleDart m hm p j b) t 0 ∈
      Ioo (physicalTranslation m p 0 + (j.val : ℝ) + 1 / 2)
        (physicalTranslation m p 0 + (j.val : ℝ) + 3 / 2) := by
  rw [oldLensArc_formula m hm p j b t ht]
  have hb := lensOldParameter_bounds m hm p j b t ht
  simp only [Matrix.cons_val_zero]
  constructor <;> linarith [hb.1, hb.2]

/-- Closed actual cap pieces lie in the same literal open slab. -/
theorem capLensArc_axial_bounds (m : ℕ) (hm : 0 < m) (p : Fin 2)
    (j : Fin (2 * m - 1)) (b : Fin 2) (t : ℝ)
    (ht : t ∈ Icc (-portalTime m (sourceSuccessor m (smallCycleDart m hm p j b)).1)
      (portalTime m (sourceSuccessor m (smallCycleDart m hm p j b)).1)) :
    capArc m (sourceSuccessor m (smallCycleDart m hm p j b)) t 0 ∈
      Ioo (physicalTranslation m p 0 + (j.val : ℝ) + 1 / 2)
        (physicalTranslation m p 0 + (j.val : ℝ) + 3 / 2) := by
  have hb := lensCapParameter_bounds m hm p j b t ht
  have hp : (sourceSuccessor m (smallCycleDart m hm p j b)).1.1 = p := by
    rw [sourceSuccessor_smallCycleDart]
  have hbranch : (sourceSuccessor m (smallCycleDart m hm p j b)).2 = b := by
    rw [sourceSuccessor_smallCycleDart]
  have hcoord : capArc m (sourceSuccessor m (smallCycleDart m hm p j b)) t 0 =
      physicalTranslation m p 0 + lensCapParameter m hm p j b t := by
    change physicalTranslation m (sourceSuccessor m (smallCycleDart m hm p j b)).1.1 0 +
      actualInverse m (sourceSuccessor m (smallCycleDart m hm p j b)).1.2
        (actualCapArgument m (sourceSuccessor m (smallCycleDart m hm p j b)).1
          (capForIncoming m (sourceSuccessor m (smallCycleDart m hm p j b)).1
            (sourceSuccessor m (smallCycleDart m hm p j b)).2)
          (capSourceDirection m (sourceSuccessor m (smallCycleDart m hm p j b)).1 * t)) = _
    rw [hp, hbranch]
    rfl
  rw [hcoord]
  constructor <;> linarith [hb.1, hb.2]

/-- Full actual little-circle image obeys the slab bound, by actual closed-piece exhaustion. -/
theorem pieceImage_lens_axial_bounds (m : ℕ) (hm : 0 < m) (p : Fin 2)
    (j : Fin (2 * m - 1)) (w : Plane) (hw : w ∈ pieceImage m hm (some (p, j))) :
    w 0 ∈ Ioo (physicalTranslation m p 0 + (j.val : ℝ) + 1 / 2)
      (physicalTranslation m p 0 + (j.val : ℝ) + 3 / 2) := by
  rcases hw with hw | hw
  · obtain ⟨b, t, ht, rfl⟩ := (oldPieceImage_lens_iff m hm p j w).mp hw
    exact oldLensArc_axial_bounds m hm p j b t ht
  · obtain ⟨b, t, ht, rfl⟩ := (capPieceImage_lens_iff m hm p j w).mp hw
    exact capLensArc_axial_bounds m hm p j b t ht

/-- Every point of the genuine current native little Circle is strictly in its actual root slab. -/
theorem actualLensCircle_axial_bounds (m : ℕ) (hm : 0 < m) (p : Fin 2)
    (j : Fin (2 * m - 1)) (z : Circle) :
    actualSeifertCircle m hm (some (p, j)) z 0 ∈
      Ioo (physicalTranslation m p 0 + (j.val : ℝ) + 1 / 2)
        (physicalTranslation m p 0 + (j.val : ℝ) + 3 / 2) := by
  apply pieceImage_lens_axial_bounds m hm p j
  rw [← actualSeifertCircle_range]
  exact ⟨z, rfl⟩

/-- Literal segments from the center to the actual radial boundary stay in the same open root slab. -/
theorem radialLensPoint_axial_bounds (m : ℕ) (hm : 0 < m) (p : Fin 2)
    (j : Fin (2 * m - 1)) (z : Circle) (r : ℝ) (hr0 : 0 ≤ r) (hr : r ≤ lensRadius m hm p j z) :
    lensCenter m p j 0 + r * (z : ℂ).re ∈
      Ioo (physicalTranslation m p 0 + (j.val : ℝ) + 1 / 2)
        (physicalTranslation m p 0 + (j.val : ℝ) + 3 / 2) := by
  have hb := actualLensCircle_axial_bounds m hm p j ((lensDirection m hm p j).symm z)
  rw [actualLensCircle_radius_formula] at hb
  simp only [Matrix.cons_val_zero] at hb
  have hc : lensCenter m p j 0 ∈
      Ioo (physicalTranslation m p 0 + (j.val : ℝ) + 1 / 2)
        (physicalTranslation m p 0 + (j.val : ℝ) + 3 / 2) := by
    simp only [lensCenter, Matrix.cons_val_zero]
    constructor <;> linarith
  rcases le_total 0 (z : ℂ).re with hz | hz
  · have hl := mul_nonneg hr0 hz
    have hu := mul_le_mul_of_nonneg_right hr hz
    constructor <;> linarith [hc.1, hb.2]
  · have hl := mul_le_mul_of_nonpos_right hr hz
    have hu := mul_nonpos_of_nonneg_of_nonpos hr0 hz
    constructor <;> linarith [hb.1, hc.2]

/-- Source orientation is the actual discrete sign, independent of all clock scale factors. -/
theorem lensOrientation_eq_one_or_neg_one (m : ℕ) (p : Fin 2) (j : Fin (2 * m - 1)) :
    lensOrientation m p j = 1 ∨ lensOrientation m p j = -1 := by
  have he : (lensOrientation m p j - 1) * (lensOrientation m p j + 1) = 0 := by
    nlinarith [lensOrientation_sq m p j]
  rcases mul_eq_zero.mp he with hh | hh
  · left; linarith
  · right; linarith

/-- The literal Circle exponential clock has positive parameter, separately from source orientation. -/
theorem lensCircleClock_positive (m : ℕ) (hm : 0 < m) (p : Fin 2) (j : Fin (2 * m - 1)) :
    0 < 2 * Real.pi / (smallCircleData m hm p j).period :=
  div_pos (mul_pos (by norm_num) Real.pi_pos) (smallCircleData m hm p j).period_pos

/-- Normalization has the actual squared inverse-radius determinant factor; it introduces no sign choice. -/
theorem lensDirection_angularDet_eq (m : ℕ) (hm : 0 < m) (p : Fin 2)
    (j : Fin (2 * m - 1)) (θ : ℝ) :
    CircleRadialDirectionDiffeomorph.angularDet (fun z => (lensDirection m hm p j z : ℂ)) θ =
      (‖lensComplexCurve m hm p j (Circle.exp θ)‖⁻¹) ^ 2 *
        CircleRadialDirectionDiffeomorph.angularDet (lensComplexCurve m hm p j) θ := by
  let g : ℝ → ℂ := fun t => lensComplexCurve m hm p j (Circle.exp t)
  let a : ℝ → ℝ := fun t => ‖g t‖⁻¹
  have hgs : ContDiff ℝ ∞ g := ((lensComplexCurve_contMDiff m hm p j).comp contMDiff_circleExp).contDiff
  have has : ContDiffAt ℝ ∞ a θ :=
    ((contDiffAt_norm ℝ (lensComplexCurve_ne_zero m hm p j (Circle.exp θ))).comp θ hgs.contDiffAt).inv
      (norm_ne_zero_iff.mpr (lensComplexCurve_ne_zero m hm p j (Circle.exp θ)))
  have he : (fun t => (lensDirection m hm p j (Circle.exp t) : ℂ)) = (a • g) := by
    funext t
    rw [lensDirection_coe_apply]
    simp [a, g, Complex.real_smul, div_eq_mul_inv, mul_comm]
  let v : ℂ := deriv a θ • g θ + a θ • deriv g θ
  have hv : HasDerivAt (fun t => (lensDirection m hm p j (Circle.exp t) : ℂ)) v θ := by
    rw [he]
    exact ((has.differentiableAt (by simp)).hasDerivAt.smul
      (hgs.differentiable (by simp) θ).hasDerivAt).congr_deriv (by dsimp [v]; exact add_comm _ _)
  have hval : (lensDirection m hm p j (Circle.exp θ) : ℂ) = a θ • g θ := congrFun he θ
  rw [CircleRadialDirectionDiffeomorph.angularDet, hv.deriv, hval]
  change (a θ • g θ).re * v.im - (a θ • g θ).im * v.re = a θ ^ 2 * _
  simp only [v, CircleRadialDirectionDiffeomorph.angularDet, g, Complex.real_smul,
    Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, add_zero]
  ring

/-- The actual native direction diffeomorphism has precisely the original little-circle orientation. -/
theorem lensDirection_orientation_pos (m : ℕ) (hm : 0 < m) (p : Fin 2)
    (j : Fin (2 * m - 1)) (θ : ℝ) :
    0 < lensOrientation m p j *
      CircleRadialDirectionDiffeomorph.angularDet (fun z => (lensDirection m hm p j z : ℂ)) θ := by
  rw [lensDirection_angularDet_eq]
  have hn : 0 < (‖lensComplexCurve m hm p j (Circle.exp θ)‖⁻¹) ^ 2 :=
    sq_pos_of_ne_zero (inv_ne_zero (norm_ne_zero_iff.mpr (lensComplexCurve_ne_zero m hm p j (Circle.exp θ))))
  simpa only [mul_left_comm] using mul_pos hn (lensOrientation_angularDet_pos m hm p j θ)
end KnotHolonomy.Family.DoubleTwistSeifertLensRadialCoordinates











