import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Integer exponents for the actual tensor power estimates. Every
right-side moment lies between L2 and the PREVIOUS known finite moment.
The geometric growth also bounds the accumulated quantitative constants. -/
noncomputable section
set_option autoImplicit false
open Filter
open scoped Topology BigOperators

namespace KnotHolonomy.ContractRevision20261020.NativeMoserExponents

def nativeMoserPower : ℕ → ℕ
  | 0 => 2
  | n+1 => nativeMoserPower n + nativeMoserPower n / 2

theorem nativeMoserPower_two_le (n : ℕ) : 2 ≤ nativeMoserPower n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [nativeMoserPower]; omega

theorem nativeMoserPower_lower_linear (n : ℕ) : n+2 ≤ nativeMoserPower n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have ht := nativeMoserPower_two_le n
    simp only [nativeMoserPower]
    omega

theorem nativeMoserPower_three_growth (n : ℕ) :
    4 * nativeMoserPower n ≤ 3 * nativeMoserPower (n+1) := by
  have ht := nativeMoserPower_two_le n
  simp only [nativeMoserPower]
  omega

theorem nativeMoserPower_upper_next (n : ℕ) : nativeMoserPower (n+1) ≤ 4^(n+1) := by
  induction n with
  | zero => norm_num [nativeMoserPower]
  | succ n ih =>
    have hdiv := Nat.div_le_self (nativeMoserPower (n+1)) 2
    have hmul := Nat.mul_le_mul_left 4 ih
    simp only [nativeMoserPower,pow_succ] at *
    omega

theorem nativeMoserPower_next_budget (n : ℕ) :
    2 ≤ 2 * nativeMoserPower (n+1) ∧
      2 * nativeMoserPower (n+1) ≤ 4 * nativeMoserPower n ∧
      (2 : ℝ) ≤ (8/3 : ℝ) * ((nativeMoserPower (n+1)-1 : ℕ) : ℝ) ∧
      (8/3 : ℝ) * ((nativeMoserPower (n+1)-1 : ℕ) : ℝ) ≤
        (4 * nativeMoserPower n : ℕ) := by
  have ht := nativeMoserPower_two_le n
  have ht' := nativeMoserPower_two_le (n+1)
  have htwo : 2 * nativeMoserPower (n+1) ≤ 4 * nativeMoserPower n := by
    simp only [nativeMoserPower]
    omega
  have hlo : 1 ≤ nativeMoserPower (n+1)-1 := by omega
  have hhi : 8 * (nativeMoserPower (n+1)-1) ≤ 3 * (4 * nativeMoserPower n) := by
    simp only [nativeMoserPower]
    omega
  refine ⟨by omega,htwo,?_,?_⟩
  · have h : (1 : ℝ) ≤ ((nativeMoserPower (n+1)-1 : ℕ) : ℝ) := by exact_mod_cast hlo
    linarith
  · have h : (8 : ℝ) * ((nativeMoserPower (n+1)-1 : ℕ) : ℝ) ≤
        3 * (4 * nativeMoserPower n : ℕ) := by exact_mod_cast hhi
    linarith

theorem nativeMoserPower_tendsto : Tendsto nativeMoserPower atTop atTop := by
  refine tendsto_atTop_mono (fun n => ?_) tendsto_id
  exact (by omega : n ≤ n+2).trans (nativeMoserPower_lower_linear n)

theorem nativeMoserPower_geometric (n : ℕ) :
    (2 : ℝ) ≤ (nativeMoserPower n : ℝ) * (3/4 : ℝ)^n := by
  induction n with
  | zero => norm_num [nativeMoserPower]
  | succ n ih =>
    have hg : (4 : ℝ) * nativeMoserPower n ≤ 3 * nativeMoserPower (n+1) :=
      by exact_mod_cast nativeMoserPower_three_growth n
    have hp : 0 ≤ (3/4 : ℝ)^n := by positivity
    have hmul := mul_le_mul_of_nonneg_right hg hp
    rw [pow_succ]
    nlinarith

def nativeMoserExponentSum : ℕ → ℝ
  | 0 => 0
  | n+1 => nativeMoserExponentSum n + ((n : ℝ)+2) / (4 * nativeMoserPower (n+1))

theorem nativeMoserExponent_increment_bound (n : ℕ) :
    ((n : ℝ)+2) / (4 * nativeMoserPower (n+1)) ≤
      ((n : ℝ)+2) / 8 * (3/4 : ℝ)^(n+1) := by
  have ht : (0 : ℝ) < nativeMoserPower (n+1) := by
    exact_mod_cast (by have h := nativeMoserPower_two_le (n+1); omega : 0 < nativeMoserPower (n+1))
  apply (div_le_iff₀ (by positivity : (0 : ℝ) < 4 * nativeMoserPower (n+1))).mpr
  have h := mul_le_mul_of_nonneg_left (nativeMoserPower_geometric (n+1))
    (show 0 ≤ ((n : ℝ)+2)/2 by positivity)
  nlinarith

theorem nativeMoserExponentSum_tail_bound (n : ℕ) :
    nativeMoserExponentSum n ≤ 15/8 - (3*(n : ℝ)+15)/8 * (3/4 : ℝ)^n := by
  induction n with
  | zero => norm_num [nativeMoserExponentSum]
  | succ n ih =>
    rw [nativeMoserExponentSum]
    have h := add_le_add ih (nativeMoserExponent_increment_bound n)
    convert h using 1 <;> simp only [Nat.cast_add,Nat.cast_one,pow_succ] <;> ring

theorem nativeMoserExponentSum_nonneg (n : ℕ) : 0 ≤ nativeMoserExponentSum n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [nativeMoserExponentSum]; positivity

theorem nativeMoserExponentSum_le_two (n : ℕ) : nativeMoserExponentSum n ≤ 2 := by
  have h := nativeMoserExponentSum_tail_bound n
  have hn : 0 ≤ (3*(n : ℝ)+15)/8 * (3/4 : ℝ)^n := by positivity
  linarith

end KnotHolonomy.ContractRevision20261020.NativeMoserExponents
