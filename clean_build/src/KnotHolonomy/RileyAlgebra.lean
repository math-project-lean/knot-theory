import Mathlib.RingTheory.Polynomial.Chebyshev
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# General Riley algebra for the symmetric double-twist family

This file proves polynomial and rational identities for the displayed Riley
formula. It does not identify representations, establish a holonomy chamber,
prove monotonicity or injectivity of the ratio, or formalize gauge theory.
The integer indexing uses Mathlib's normalized Chebyshev polynomials of the
second kind: `S 0 = 1`, `S 1 = X`, and `S (n+2) = X*S (n+1)-S n`.
-/

namespace KnotHolonomy

/-- The normalized Chebyshev polynomial evaluated at a real argument. -/
noncomputable def chebyshevS (n : ℤ) (y : ℝ) : ℝ :=
  (Polynomial.Chebyshev.S ℝ n).eval y

@[simp] theorem chebyshevS_zero (y : ℝ) : chebyshevS 0 y = 1 := by
  simp [chebyshevS]

@[simp] theorem chebyshevS_one (y : ℝ) : chebyshevS 1 y = y := by
  simp [chebyshevS]

@[simp] theorem chebyshevS_two (y : ℝ) : chebyshevS 2 y = y ^ 2 - 1 := by
  simp [chebyshevS, Polynomial.Chebyshev.S_two]

@[simp] theorem chebyshevS_at_two (n : ℤ) : chebyshevS n 2 = (n : ℝ) + 1 := by
  simp [chebyshevS]

theorem chebyshevS_add_two (n : ℤ) (y : ℝ) :
    chebyshevS (n + 2) y = y * chebyshevS (n + 1) y - chebyshevS n y := by
  simp [chebyshevS, Polynomial.Chebyshev.S_add_two]

/-- The exact quadratic Chebyshev identity, valid at every real argument. -/
theorem chebyshevS_quadratic_identity (m : ℤ) (y : ℝ) :
    chebyshevS m y ^ 2 - y * chebyshevS m y * chebyshevS (m - 1) y +
      chebyshevS (m - 1) y ^ 2 = 1 := by
  have h := congrArg (fun p : Polynomial ℝ => p.eval y)
    (Polynomial.Chebyshev.S_sq_add_S_sq ℝ (m - 1))
  simp only [Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_pow,
    Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_one,
    sub_add_cancel] at h
  dsimp [chebyshevS]
  linear_combination h

/-- The trace argument in the symmetric full Riley equation. -/
noncomputable def rileyTau (m : ℤ) (X y : ℝ) : ℝ :=
  2 + (y - 2) * (y + 2 - X) * chebyshevS (m - 1) y ^ 2

/-- The coefficient in the symmetric full Riley equation. -/
noncomputable def rileyMu (m : ℤ) (X y : ℝ) : ℝ :=
  1 + (y + 2 - X) * chebyshevS (m - 1) y *
    (chebyshevS m y - chebyshevS (m - 1) y)

/-- The full displayed symmetric Riley expression, for every integer index. -/
noncomputable def rileyF (m : ℤ) (X y : ℝ) : ℝ :=
  chebyshevS m (rileyTau m X y) -
    rileyMu m X y * chebyshevS (m - 1) (rileyTau m X y)

/-- The rational ratio used in the chamber argument.

Real division is total; later cancellation theorems explicitly assume all
relevant denominator factors are nonzero. -/
noncomputable def rileyH (m : ℤ) (z : ℝ) : ℝ :=
  (chebyshevS m z - chebyshevS (m - 1) z) /
    ((z - 2) * chebyshevS (m - 1) z)

/-- The diagonal equation implies `tau = y` without any division. -/
theorem rileyTau_eq_of_diagonal (m : ℤ) (X y : ℝ)
    (h : (y + 2 - X) * chebyshevS (m - 1) y ^ 2 = 1) :
    rileyTau m X y = y := by
  dsimp [rileyTau]
  calc
    2 + (y - 2) * (y + 2 - X) * chebyshevS (m - 1) y ^ 2 =
        2 + (y - 2) * ((y + 2 - X) * chebyshevS (m - 1) y ^ 2) := by ring
    _ = y := by rw [h]; ring

/-- Away from the reducible endpoint, `tau = y` is exactly the diagonal equation. -/
theorem rileyTau_eq_iff_diagonal (m : ℤ) (X y : ℝ) (hy : y ≠ 2) :
    rileyTau m X y = y ↔
      (y + 2 - X) * chebyshevS (m - 1) y ^ 2 = 1 := by
  constructor
  · intro h
    have hprod : (y - 2) *
        ((y + 2 - X) * chebyshevS (m - 1) y ^ 2 - 1) = 0 := by
      dsimp [rileyTau] at h
      nlinarith only [h]
    exact sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_left (sub_ne_zero.mpr hy))
  · exact rileyTau_eq_of_diagonal m X y

/-- Every diagonal solution is a full Riley root, with no nonzero assumptions. -/
theorem rileyF_eq_zero_of_diagonal (m : ℤ) (X y : ℝ)
    (h : (y + 2 - X) * chebyshevS (m - 1) y ^ 2 = 1) :
    rileyF m X y = 0 := by
  rw [rileyF, rileyTau_eq_of_diagonal m X y h]
  dsimp [rileyMu]
  calc
    chebyshevS m y -
        (1 + (y + 2 - X) * chebyshevS (m - 1) y *
          (chebyshevS m y - chebyshevS (m - 1) y)) * chebyshevS (m - 1) y =
        (chebyshevS m y - chebyshevS (m - 1) y) *
          (1 - (y + 2 - X) * chebyshevS (m - 1) y ^ 2) := by ring
    _ = 0 := by rw [h]; ring

/-- The lower physical-strip endpoint is never a Riley root. -/
@[simp] theorem rileyF_lower_boundary (m : ℤ) (X : ℝ) :
    rileyF m X (X - 2) = 1 := by
  simp [rileyF, rileyTau, rileyMu]

/-- The upper endpoint value, valid for all integer `m` (in particular `m ≥ 2`). -/
@[simp] theorem rileyF_upper_boundary (m : ℤ) (X : ℝ) :
    rileyF m X 2 = 1 - (m : ℝ) ^ 2 * (4 - X) := by
  simp [rileyF, rileyTau, rileyMu]
  ring

/-- Exact coefficient-ratio identity. The hypotheses are its two denominator factors. -/
theorem rileyMu_sub_one (m : ℤ) (X y : ℝ) (hy : y ≠ 2)
    (hS : chebyshevS (m - 1) y ≠ 0) :
    rileyMu m X y - 1 = (rileyTau m X y - 2) * rileyH m y := by
  dsimp [rileyMu, rileyTau, rileyH]
  field_simp
  ring

/-- Exact full Riley factorization with all four denominator factors explicit.

This identity does not assert injectivity of `rileyH`: comparing its values at
`tau` and `y` requires additional analytic hypotheses. -/
theorem rileyF_factorization (m : ℤ) (X y : ℝ) (hy : y ≠ 2)
    (hSy : chebyshevS (m - 1) y ≠ 0) (htau : rileyTau m X y ≠ 2)
    (hStau : chebyshevS (m - 1) (rileyTau m X y) ≠ 0) :
    rileyF m X y = chebyshevS (m - 1) (rileyTau m X y) *
      (rileyTau m X y - 2) * (rileyH m (rileyTau m X y) - rileyH m y) := by
  have hmu := rileyMu_sub_one m X y hy hSy
  have ht : (rileyTau m X y - 2) * chebyshevS (m - 1) (rileyTau m X y) *
      rileyH m (rileyTau m X y) =
      chebyshevS m (rileyTau m X y) - chebyshevS (m - 1) (rileyTau m X y) := by
    dsimp [rileyH]
    exact mul_div_cancel₀ _ (mul_ne_zero (sub_ne_zero.mpr htau) hStau)
  dsimp [rileyF]
  linear_combination -ht - chebyshevS (m - 1) (rileyTau m X y) * hmu

/-- Under the four nonzero conditions, the full equation is equality of H values. -/
theorem rileyF_eq_zero_iff_H_eq (m : ℤ) (X y : ℝ) (hy : y ≠ 2)
    (hSy : chebyshevS (m - 1) y ≠ 0) (htau : rileyTau m X y ≠ 2)
    (hStau : chebyshevS (m - 1) (rileyTau m X y) ≠ 0) :
    rileyF m X y = 0 ↔ rileyH m (rileyTau m X y) = rileyH m y := by
  rw [rileyF_factorization m X y hy hSy htau hStau]
  simp only [mul_eq_zero, hStau, sub_ne_zero.mpr htau, false_or, sub_eq_zero]

/-- An exact root outside the small chamber: a physical-strip full Riley root
need not satisfy the diagonal equation. This is a counterexample, not a finite
substitute for any of the preceding general identities. -/
theorem riley_m2_nondiagonal_counterexample :
    (5 / 6 : ℝ) - 2 < -1 ∧ (-1 : ℝ) < 2 ∧
    rileyTau 2 (5 / 6) (-1) = 3 / 2 ∧
    rileyMu 2 (5 / 6) (-1) = 5 / 6 ∧
    rileyF 2 (5 / 6) (-1) = 0 ∧
    rileyTau 2 (5 / 6) (-1) ≠ -1 ∧
    rileyH 2 (-1) = 1 / 3 ∧ rileyH 2 (3 / 2) = 1 / 3 := by
  norm_num [rileyF, rileyTau, rileyMu, rileyH, chebyshevS,
    Polynomial.Chebyshev.S_two, Polynomial.Chebyshev.S_one]

end KnotHolonomy


