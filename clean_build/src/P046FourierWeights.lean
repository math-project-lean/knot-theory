import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 1200000

open MeasureTheory Module
open scoped ENNReal

namespace P046.FourierWeights

variable {E : Type*} [NormedAddCommGroup E]

/-- The literal radial weight used by the fixed E08/E10 Fourier completion. -/
def bracket (x : E) : ℝ := Real.sqrt (1 + ‖x‖ ^ 2)

theorem bracket_pos (x : E) : 0 < bracket x :=
  Real.sqrt_pos.mpr (by positivity)

theorem bracket_nonneg (x : E) : 0 ≤ bracket x := (bracket_pos x).le

theorem bracket_sq (x : E) : bracket x ^ 2 = 1 + ‖x‖ ^ 2 :=
  Real.sq_sqrt (by positivity)

theorem one_le_bracket (x : E) : 1 ≤ bracket x := by
  unfold bracket
  exact (Real.le_sqrt (by norm_num) (by positivity)).mpr (by nlinarith [sq_nonneg ‖x‖])

theorem bracket_neg (x : E) : bracket (-x) = bracket x := by
  simp only [bracket, norm_neg]

theorem bracket_sub_rev (x y : E) : bracket (y-x) = bracket (x-y) := by
  simp only [bracket, norm_sub_rev]

/-- A Peetre bound proved only from the norm triangle inequality.  The harmless
constant 2 is independent of the chart, rank, and sign of the Sobolev order. -/
theorem bracket_add_le (x y : E) : bracket (x+y) ≤ 2 * bracket x * bracket y := by
  have hnorm := norm_add_le x y
  have hsq : ‖x+y‖ ^ 2 ≤ (‖x‖ + ‖y‖) ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr hnorm
  apply (sq_le_sq₀ (bracket_nonneg _)
    (mul_nonneg (mul_nonneg (by norm_num) (bracket_nonneg x)) (bracket_nonneg y))).mp
  rw [mul_pow, mul_pow, bracket_sq, bracket_sq, bracket_sq]
  nlinarith [sq_nonneg (‖x‖-‖y‖), sq_nonneg (‖x‖*‖y‖)]

theorem bracket_ratio_le (x y : E) :
    bracket x / bracket y ≤ 2 * bracket (x-y) := by
  apply (div_le_iff₀ (bracket_pos y)).mpr
  simpa only [sub_add_cancel] using bracket_add_le (x-y) y

/-- Both signs are essential: for negative order the same estimate is applied
with the two frequencies exchanged. -/
theorem signed_ratio_bound (t : ℤ) (x y : E) :
    (bracket x / bracket y) ^ t ≤
      (2 : ℝ) ^ t.natAbs * bracket (x-y) ^ t.natAbs := by
  cases t with
  | ofNat n =>
      simpa only [Int.ofNat_eq_natCast, Int.natAbs_natCast, zpow_natCast, mul_pow] using
        pow_le_pow_left₀ (le_of_lt (div_pos (bracket_pos x) (bracket_pos y)))
          (bracket_ratio_le x y) n
  | negSucc n =>
      have h := pow_le_pow_left₀
        (le_of_lt (div_pos (bracket_pos y) (bracket_pos x)))
          (bracket_ratio_le y x) (n+1)
      change (bracket x / bracket y) ^ (-((n+1 : ℕ) : ℤ)) ≤
        (2 : ℝ) ^ (n+1) * bracket (x-y) ^ (n+1)
      rw [zpow_neg, zpow_natCast, ← inv_pow, inv_div]
      simpa only [mul_pow, bracket_sub_rev] using h

def weight (s : ℤ) (x : E) : ℝ := bracket x ^ s

theorem weight_pos (s : ℤ) (x : E) : 0 < weight s x :=
  zpow_pos (bracket_pos x) s

theorem weight_ratio (s : ℤ) (x y : E) :
    weight (s+1) x * bracket y ^ (-1 : ℤ) * weight (-s) y =
      (bracket x / bracket y) ^ (s+1) := by
  unfold weight
  rw [mul_assoc, ← zpow_add₀ (bracket_pos y).ne']
  rw [show (-1 : ℤ) + -s = -(s+1) by omega, zpow_neg, div_zpow, div_eq_mul_inv]

/-- The exact finite derivative count fixed in the P046 registry. -/
def jetHalfOrder (d : ℕ) (s : ℤ) : ℕ :=
  1 + (d + max s.natAbs (s+1).natAbs) / 2

def decayOrder (d : ℕ) (s : ℤ) : ℤ :=
  - (2 * jetHalfOrder d s : ℕ) + (s+1).natAbs

theorem jet_budget_strict (d : ℕ) (s : ℤ) :
    d + max s.natAbs (s+1).natAbs < 2 * jetHalfOrder d s := by
  unfold jetHalfOrder
  omega

theorem decayOrder_lt_neg_dimension (d : ℕ) (s : ℤ) : decayOrder d s < -(d : ℤ) := by
  have := jet_budget_strict d s
  have := le_max_right s.natAbs (s+1).natAbs
  unfold decayOrder
  omega

/-- The weighted Fourier kernel retains exponent `|s+1|`, including the
crossing from order -1 to order 0. -/
theorem weighted_kernel_bound (s : ℤ) (M : ℕ) (x y : E) (A a : ℝ)
    (hA : 0 ≤ A)
    (ha : a ≤ A * bracket (x-y) ^ (-(2*M : ℕ) : ℤ) * bracket y ^ (-1 : ℤ)) :
    weight (s+1) x * a * weight (-s) y ≤
      A * (2 : ℝ) ^ (s+1).natAbs *
        bracket (x-y) ^ (-(2*M : ℕ) + (s+1).natAbs : ℤ) := by
  have h0 : 0 ≤ bracket (x-y) ^ (-(2*M : ℕ) : ℤ) :=
    (zpow_pos (bracket_pos _) _).le
  calc
    weight (s+1) x * a * weight (-s) y ≤
        weight (s+1) x *
          (A * bracket (x-y) ^ (-(2*M : ℕ) : ℤ) * bracket y ^ (-1 : ℤ)) *
          weight (-s) y := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left ha (weight_pos _ _).le) (weight_pos _ _).le
    _ = A * bracket (x-y) ^ (-(2*M : ℕ) : ℤ) *
        (bracket x / bracket y) ^ (s+1) := by
      rw [← weight_ratio]
      ring
    _ ≤ A * bracket (x-y) ^ (-(2*M : ℕ) : ℤ) *
        ((2 : ℝ) ^ (s+1).natAbs * bracket (x-y) ^ (s+1).natAbs) :=
      mul_le_mul_of_nonneg_left (signed_ratio_bound (s+1) x y) (mul_nonneg hA h0)
    _ = _ := by
      rw [zpow_add₀ (bracket_pos _).ne', zpow_natCast]
      ring

variable [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

theorem bracket_zpow_integrable {μ : Measure E} [μ.IsAddHaarMeasure]
    (t : ℤ) (ht : t < -(finrank ℝ E : ℤ)) :
    Integrable (fun x : E => bracket x ^ t) μ := by
  have hr : (finrank ℝ E : ℝ) < -(t : ℝ) := by
    have ht' : (t : ℝ) < -(finrank ℝ E : ℝ) := by exact_mod_cast ht
    linarith
  have h := integrable_rpow_neg_one_add_norm_sq (μ := μ) hr
  convert h using 1
  funext x
  rw [show -(-(t : ℝ)) / 2 = (t : ℝ) / 2 by ring]
  rw [Real.rpow_div_two_eq_sqrt (t : ℝ) (by positivity), Real.rpow_intCast]
  rfl

/-- In particular this covers both physical dimensions 3 and 4 with the exact
finite derivative budget; no all-orders constant has been asserted. -/
theorem exact_decay_integrable {μ : Measure E} [μ.IsAddHaarMeasure]
    (s : ℤ) : Integrable (fun x : E => bracket x ^ decayOrder (finrank ℝ E) s) μ :=
  bracket_zpow_integrable _ (decayOrder_lt_neg_dimension _ _)

end P046.FourierWeights
