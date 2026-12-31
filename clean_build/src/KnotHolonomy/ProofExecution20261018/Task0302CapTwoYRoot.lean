import KnotHolonomy.ProofExecution20261018.Task0302PortTwoCoordinates
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Shift

/-! Uniform small-epsilon y-root0 on the original full closed cap2 and its actual raw consumer.
This scalar stage proves no north-fibre count, degree, or original numeric value. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Topology
open scoped ContDiff
namespace KnotHolonomy.ProofExecution20261018.Task0302.CapTwoYRoot
open KnotHolonomy.Geometry KnotHolonomy.Family
open SeifertPositiveSurfaceSpine DoubleTwistSeifertPositiveBandSurface DoubleTwistSeifertNegativeBowl
open DoubleTwistSeifertGlobalPortSources DoubleTwistSeifertCarrierEndTrimming
variable (m : ℕ) (hm : 0 < m)

private theorem endClock_two_deriv_zero : deriv (endClock m hm 2) 0 = 0 := by
  have he : (fun y : ℝ => endClock m hm 2 (-y)) = endClock m hm 2 := by
    funext y
    rw [endClock_formula, endClock_formula, capGap_even]
  have hd : deriv (endClock m hm 2) 0 = -deriv (endClock m hm 2) 0 := by
    calc
      _ = deriv (fun y : ℝ => endClock m hm 2 (-y)) 0 := by rw [he]
      _ = _ := by simpa only [neg_zero] using deriv_comp_neg (endClock m hm 2) (0 : ℝ)
  linarith

private theorem cap_two_deriv_bound : ∃ M : ℝ, 0 ≤ M ∧
    ∀ y ∈ Icc (-3 * endRadius m hm 2 / 2) (3 * endRadius m hm 2 / 2),
      |deriv (endClock m hm 2) y| ≤ M * |y| := by
  let d := deriv (endClock m hm 2)
  let K := Icc (-3 * endRadius m hm 2 / 2) (3 * endRadius m hm 2 / 2)
  have hd : ContDiff ℝ ∞ d := (contDiff_infty_iff_deriv.mp (endClock_smooth m hm 2)).2
  have hd1 : ContDiff ℝ 1 d := hd.of_le (by simp)
  have hdiff : Differentiable ℝ d := hd.differentiable (by simp)
  have hd0 : d 0 = 0 := endClock_two_deriv_zero m hm
  have hK : IsCompact K := isCompact_Icc
  have h0 : (0 : ℝ) ∈ K := by
    constructor <;> linarith [endRadius_pos m hm (2 : Fin 4)]
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hd1.continuous_deriv_one.continuousOn
  refine ⟨M, le_trans (norm_nonneg _) (hM 0 h0), ?_⟩
  intro y hy
  have hMVT := Convex.norm_image_sub_le_of_norm_deriv_le
    (fun x (_hx : x ∈ K) => hdiff x) hM (convex_Icc _ _) h0 hy
  simpa only [Real.norm_eq_abs, hd0, sub_zero] using hMVT

/-- The smallness bound is internally produced from original smooth/even endClock2. -/
theorem exists_capTwo_y_root_zero : ∃ δ : ℝ, 0 < δ ∧
    ∀ ε ∈ Ioo 0 δ, ∀ y ∈ Icc (-3 * endRadius m hm 2 / 2) (3 * endRadius m hm 2 / 2),
      y - ε * deriv (endClock m hm 2) y / Real.sqrt (1 + (deriv (endClock m hm 2) y)^2) = 0 →
        y = 0 := by
  obtain ⟨M, hM, hbound⟩ := cap_two_deriv_bound m hm
  refine ⟨1 / (M + 1), by positivity, ?_⟩
  intro ε hε y hy he
  let d := deriv (endClock m hm 2)
  let k := Real.sqrt (1 + (d y)^2)
  have hk : 1 ≤ k := by
    calc
      (1 : ℝ) = Real.sqrt 1 := by rw [Real.sqrt_one]
      _ ≤ Real.sqrt (1 + (d y)^2) := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (d y)])
  have hkpos : 0 < k := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) hk
  have hquot : |d y / k| ≤ |d y| := by
    rw [abs_div, abs_of_pos hkpos]
    apply (div_le_iff₀ hkpos).mpr
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hk (abs_nonneg (d y))
  have hεM1 : ε * (M + 1) < 1 :=
    (lt_div_iff₀ (by linarith : 0 < M + 1)).mp hε.2
  have hεM : ε * M < 1 := by nlinarith [hε.1]
  have hyEq : y = ε * (d y / k) := by
    calc
      y = ε * d y / k := sub_eq_zero.mp he
      _ = ε * (d y / k) := by ring
  have habs : |y| ≤ (ε * M) * |y| := by
    calc
      |y| = |ε * (d y / k)| := congrArg abs hyEq
      _ = ε * |d y / k| := by rw [abs_mul, abs_of_pos hε.1]
      _ ≤ ε * |d y| := mul_le_mul_of_nonneg_left hquot hε.1.le
      _ ≤ ε * (M * |y|) := mul_le_mul_of_nonneg_left (hbound y hy) hε.1.le
      _ = (ε * M) * |y| := by ring
  by_contra hn
  have hypos : 0 < |y| := abs_pos.mpr hn
  have hlt : (ε * M) * |y| < 1 * |y| := mul_lt_mul_of_pos_right hεM hypos
  exact not_lt_of_ge habs (by simpa only [one_mul] using hlt)

/-- Direct consumer of the original actual cap2 raw(-epsilon) coordinate theorem. -/
theorem exists_capTwo_raw_y_eq_neg_two_iff : ∃ δ : ℝ, 0 < δ ∧
    ∀ ε ∈ Ioo 0 δ, ∀ y ∈ Icc (-3 * endRadius m hm 2 / 2) (3 * endRadius m hm 2 / 2),
      (KnotHolonomy.Handoff20261011.TargetSeifertPairing.rawNormalOffset m hm (-ε)
        (bowlInclusion m hm (bowlBoundaryCircle m hm (portSource m hm 2 y)))) 1 = -2 ↔ y = 0 := by
  obtain ⟨δ, hδ, hroot⟩ := exists_capTwo_y_root_zero m hm
  refine ⟨δ, hδ, ?_⟩
  intro ε hε y hy
  have hcoord := congrArg (fun w : DoubleTwistSeifertPositiveBandSurface.Space => w 1)
    (PortTwoCoordinates.capTwo_rawNormalOffset_coordinates m hm ε y hy)
  change (KnotHolonomy.Handoff20261011.TargetSeifertPairing.rawNormalOffset m hm (-ε)
    (bowlInclusion m hm (bowlBoundaryCircle m hm (portSource m hm 2 y)))) 1 =
      -2 + y - ε * deriv (endClock m hm 2) y / Real.sqrt (1 + (deriv (endClock m hm 2) y)^2) at hcoord
  constructor
  · intro he
    apply hroot ε hε y hy
    linarith [hcoord]
  · intro he
    subst y
    rw [hcoord]
    simp [endClock_two_deriv_zero]

#check exists_capTwo_y_root_zero
#check exists_capTwo_raw_y_eq_neg_two_iff
#print axioms exists_capTwo_y_root_zero
#print axioms exists_capTwo_raw_y_eq_neg_two_iff
#print exists_capTwo_y_root_zero
#print exists_capTwo_raw_y_eq_neg_two_iff
end KnotHolonomy.ProofExecution20261018.Task0302.CapTwoYRoot
