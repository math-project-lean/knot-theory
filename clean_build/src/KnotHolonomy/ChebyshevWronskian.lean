import KnotHolonomy.RileyAlgebra
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.NormNum

namespace KnotHolonomy
open Polynomial

noncomputable def chebyshevG (n : ℕ) : Polynomial ℝ :=
  Polynomial.Chebyshev.S ℝ (n : ℤ) - Polynomial.Chebyshev.S ℝ ((n : ℤ) - 1)

@[simp] theorem chebyshevG_zero : chebyshevG 0 = 1 := by
  simp [chebyshevG, Polynomial.Chebyshev.S_neg_one]

@[simp] theorem chebyshevG_one : chebyshevG 1 = X - 1 := by
  simp [chebyshevG]

theorem chebyshevG_add_two (n : ℕ) :
    chebyshevG (n + 2) = X * chebyshevG (n + 1) - chebyshevG n := by
  have h₁ := Polynomial.Chebyshev.S_add_two ℝ (n : ℤ)
  have h₂ := Polynomial.Chebyshev.S_add_two ℝ ((n : ℤ) - 1)
  dsimp [chebyshevG]
  push_cast
  simp only [add_sub_cancel_right, sub_add_cancel] at h₂ ⊢
  rw [show (n : ℤ) - 1 + 2 = (n : ℤ) + 1 by omega] at h₂
  rw [show (n : ℤ) + 2 - 1 = (n : ℤ) + 1 by omega]
  rw [h₁]
  linear_combination -h₂

noncomputable def chebyshevWronskian (n : ℕ) : Polynomial ℝ :=
  (chebyshevG (n + 1)).derivative * chebyshevG n -
    chebyshevG (n + 1) * (chebyshevG n).derivative

@[simp] theorem chebyshevWronskian_zero : chebyshevWronskian 0 = 1 := by
  simp [chebyshevWronskian]

theorem chebyshevWronskian_succ (n : ℕ) :
    chebyshevWronskian (n + 1) = chebyshevG (n + 1) ^ 2 + chebyshevWronskian n := by
  unfold chebyshevWronskian
  rw [show n + 1 + 1 = n + 2 by omega, chebyshevG_add_two]
  simp only [derivative_sub, derivative_mul, derivative_X]
  ring

theorem chebyshevWronskian_pos (n : ℕ) (z : ℝ) :
    0 < (chebyshevWronskian n).eval z := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [chebyshevWronskian_succ]
    simp only [eval_add, eval_pow]
    positivity

theorem chebyshevG_sub (n : ℕ) :
    chebyshevG (n + 1) - chebyshevG n =
      (X - 2) * Polynomial.Chebyshev.S ℝ (n : ℤ) := by
  have h := Polynomial.Chebyshev.S_add_two ℝ ((n : ℤ) - 1)
  dsimp [chebyshevG]
  push_cast
  simp only [add_sub_cancel_right, sub_add_cancel] at h ⊢
  rw [show (n : ℤ) - 1 + 2 = (n : ℤ) + 1 by omega] at h
  linear_combination h

theorem rileyH_eq_chebyshevG (n : ℕ) (z : ℝ) :
    rileyH ((n : ℤ) + 1) z = (chebyshevG (n + 1)).eval z /
      ((chebyshevG (n + 1)).eval z - (chebyshevG n).eval z) := by
  have h := congrArg (fun p : Polynomial ℝ => p.eval z) (chebyshevG_sub n)
  simp only [eval_sub, eval_mul, eval_X, eval_ofNat] at h
  rw [h]
  simp [rileyH, chebyshevG, chebyshevS]

theorem rileyH_hasDerivAt (n : ℕ) (z : ℝ)
    (hz : (z - 2) * chebyshevS (n : ℤ) z ≠ 0) :
    HasDerivAt (rileyH ((n : ℤ) + 1))
      (-(chebyshevWronskian n).eval z / ((z - 2) * chebyshevS (n : ℤ) z) ^ 2) z := by
  have hden : (chebyshevG (n + 1)).eval z - (chebyshevG n).eval z =
      (z - 2) * chebyshevS (n : ℤ) z := by
    simpa [chebyshevS] using congrArg (fun p : Polynomial ℝ => p.eval z) (chebyshevG_sub n)
  have hd := ((chebyshevG (n + 1)).hasDerivAt z).div
    (((chebyshevG (n + 1)).hasDerivAt z).sub ((chebyshevG n).hasDerivAt z))
    (hden.trans_ne hz)
  convert hd using 1
  · exact funext (fun x => rileyH_eq_chebyshevG n x)
  · simp only [Pi.sub_apply]
    rw [← hden]
    simp only [chebyshevWronskian, eval_sub, eval_mul]
    ring

theorem rileyH_deriv_neg (n : ℕ) (z : ℝ)
    (hz : (z - 2) * chebyshevS (n : ℤ) z ≠ 0) :
    deriv (rileyH ((n : ℤ) + 1)) z < 0 := by
  rw [(rileyH_hasDerivAt n z hz).deriv]
  exact div_neg_of_neg_of_pos (neg_neg_of_pos (chebyshevWronskian_pos n z))
    (sq_pos_of_ne_zero hz)

/-- Every convex set avoiding the denominator poles is a strict-decrease domain. -/
theorem rileyH_strictAntiOn (n : ℕ) {D : Set ℝ} (hD : Convex ℝ D)
    (hpole : ∀ z ∈ D, (z - 2) * chebyshevS (n : ℤ) z ≠ 0) :
    StrictAntiOn (rileyH ((n : ℤ) + 1)) D := by
  apply strictAntiOn_of_deriv_neg hD
  · exact fun z hz => (rileyH_hasDerivAt n z (hpole z hz)).continuousAt.continuousWithinAt
  · intro z hz
    exact rileyH_deriv_neg n z (hpole z (interior_subset hz))





noncomputable def chebyshevSWronskian (n : ℕ) : Polynomial ℝ :=
  (Chebyshev.S ℝ ((n : ℤ) + 1)).derivative * Chebyshev.S ℝ (n : ℤ) -
    Chebyshev.S ℝ ((n : ℤ) + 1) * (Chebyshev.S ℝ (n : ℤ)).derivative

@[simp] theorem chebyshevSWronskian_zero : chebyshevSWronskian 0 = 1 := by
  simp [chebyshevSWronskian]

theorem chebyshevSWronskian_succ (n : ℕ) :
    chebyshevSWronskian (n + 1) =
      Chebyshev.S ℝ ((n : ℤ) + 1) ^ 2 + chebyshevSWronskian n := by
  unfold chebyshevSWronskian
  push_cast
  rw [show (n : ℤ) + 1 + 1 = (n : ℤ) + 2 by omega, Chebyshev.S_add_two]
  simp only [derivative_sub, derivative_mul, derivative_X]
  ring

theorem chebyshevSWronskian_pos (n : ℕ) (z : ℝ) :
    0 < (chebyshevSWronskian n).eval z := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [chebyshevSWronskian_succ]
    simp only [eval_add, eval_pow]
    positivity

theorem chebyshevS_hasDerivAt (n : ℤ) (z : ℝ) :
    HasDerivAt (chebyshevS n) ((Chebyshev.S ℝ n).derivative.eval z) z :=
  (Chebyshev.S ℝ n).hasDerivAt z

theorem chebyshevS_derivative_nonneg_of_prefix_pos (n : ℕ) (z : ℝ)
    (hS : ∀ k ≤ n, 0 < chebyshevS (k : ℤ) z) :
    0 ≤ (Chebyshev.S ℝ (n : ℤ)).derivative.eval z := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hprev := ih (fun k hk => hS k (by omega))
    have hw := chebyshevSWronskian_pos n z
    simp only [chebyshevSWronskian, eval_sub, eval_mul] at hw
    have hn := hS n (by omega)
    have hn₁ := hS (n + 1) (by omega)
    simp only [Nat.cast_add, Nat.cast_one] at hn₁ ⊢
    dsimp [chebyshevS] at hn hn₁
    have hp : 0 < (Chebyshev.S ℝ ((n : ℤ) + 1)).derivative.eval z *
        (Chebyshev.S ℝ (n : ℤ)).eval z := by
      nlinarith [mul_nonneg hn₁.le hprev]
    exact (pos_of_mul_pos_left hp hn.le).le

theorem chebyshevS_derivative_pos_of_prefix_pos (n : ℕ) (z : ℝ)
    (hS : ∀ k ≤ n + 1, 0 < chebyshevS (k : ℤ) z) :
    0 < (Chebyshev.S ℝ ((n : ℤ) + 1)).derivative.eval z := by
  have hprev := chebyshevS_derivative_nonneg_of_prefix_pos n z (fun k hk => hS k (by omega))
  have hw := chebyshevSWronskian_pos n z
  simp only [chebyshevSWronskian, eval_sub, eval_mul] at hw
  have hn := hS n (by omega)
  have hn₁ := hS (n + 1) (by omega)
  simp only [Nat.cast_add, Nat.cast_one] at hn₁
  dsimp [chebyshevS] at hn hn₁
  have hp : 0 < (Chebyshev.S ℝ ((n : ℤ) + 1)).derivative.eval z *
      (Chebyshev.S ℝ (n : ℤ)).eval z := by
    nlinarith [mul_nonneg hn₁.le hprev]
  exact pos_of_mul_pos_left hp hn.le

end KnotHolonomy

