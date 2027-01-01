import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
Definition-only matrix/Fourier support for C0306-051. This module does not
identify the supplied matrices with a geometric operator. That identification
belongs to the separate actual application module. No inverse estimates,
integrability of the symbol integrand, boundedness or composition is asserted.
-/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false

open MeasureTheory
open scoped BigOperators FourierTransform RealInnerProductSpace

namespace I07FourierCore

abbrev Point (d : ℕ) := EuclideanSpace ℝ (Fin d)
abbrev Fibre (N : ℕ) := EuclideanSpace ℂ (Fin N)
abbrev Mat (N : ℕ) := Matrix (Fin N) (Fin N) ℂ

variable {d N : ℕ}

/-- Scalar extension of a real coefficient matrix, entry by entry. -/
def complexifyMatrix (A : Matrix (Fin N) (Fin N) ℝ) : Mat N :=
  A.map Complex.ofReal

def complexifyCoefficients (C : Fin d → Point d → Matrix (Fin N) (Fin N) ℝ) :
    Fin d → Point d → Mat N := fun j x ↦ complexifyMatrix (C j x)

def complexifyVector (v : EuclideanSpace ℝ (Fin N)) : Fibre N :=
  WithLp.toLp 2 (fun k ↦ (v k : ℂ))

/-- The principal symbol uses the positive `2πi` differential convention. -/
def p1dag (C : Fin d → Point d → Mat N) (x ξ : Point d) : Mat N :=
  (((2 * Real.pi : ℝ) : ℂ) * Complex.I) • ∑ j, (ξ j : ℂ) • C j x

/-- Explicit extension of the nonsingular matrix inverse by zero at frequency zero.
Away from zero, `Matrix.inv` is the adjugate divided by the determinant. -/
def inversePrincipal (C : Fin d → Point d → Mat N) (x ξ : Point d) : Mat N :=
  if ξ = 0 then 0 else (p1dag C x ξ)⁻¹

/-- The frequency cutoff is tested before evaluating the inverse branch. -/
def q (C : Fin d → Point d → Mat N) (χ₁ r : Point d → ℝ)
    (x ξ : Point d) : Mat N :=
  if r ξ = 0 then 0 else ((χ₁ x * r ξ : ℝ) : ℂ) • inversePrincipal C x ξ

/-- Spatial partial derivative, with the frequency held fixed. -/
def spatialPartial (a : Point d → Point d → Mat N) (j : Fin d)
    (x ξ : Point d) : Mat N :=
  fderiv ℝ (fun y ↦ a y ξ) x (EuclideanSpace.single j 1)

def b (C : Fin d → Point d → Mat N) (C₀ : Point d → Mat N)
    (χ₁ r : Point d → ℝ) (x ξ : Point d) : Mat N :=
  (∑ j, C j x * spatialPartial (q C χ₁ r) j x ξ) + C₀ x * q C χ₁ r x ξ

/-- Matrix action on exactly the same complex Euclidean fibre used by the input. -/
def matrixAction (A : Mat N) (v : Fibre N) : Fibre N := Matrix.toEuclideanLin A v

/-- Negative-exponent Fourier transform on a genuine Schwartz input. -/
def fourierInput (u : SchwartzMap (Point d) (Fibre N)) (ξ : Point d) : Fibre N :=
  ∫ y : Point d, Complex.exp (((-2 * Real.pi * ⟪y, ξ⟫ : ℝ) : ℂ) * Complex.I) • u y

/-- Positive-exponent Kohn--Nirenberg integral, initially on Schwartz inputs.
This is the total Bochner integral; analytic existence estimates are not assumed.
-/
def Op (a : Point d → Point d → Mat N)
    (u : SchwartzMap (Point d) (Fibre N)) (x : Point d) : Fibre N :=
  ∫ ξ : Point d, Complex.exp (((2 * Real.pi * ⟪x, ξ⟫ : ℝ) : ℂ) * Complex.I) •
    matrixAction (a x ξ) (fourierInput u ξ)

def OpQ (C : Fin d → Point d → Mat N) (χ₁ r : Point d → ℝ)
    (u : SchwartzMap (Point d) (Fibre N)) : Point d → Fibre N := Op (q C χ₁ r) u

def OpB (C : Fin d → Point d → Mat N) (C₀ : Point d → Mat N)
    (χ₁ r : Point d → ℝ) (u : SchwartzMap (Point d) (Fibre N)) :
    Point d → Fibre N := Op (b C C₀ χ₁ r) u

theorem p1dag_readback (C : Fin d → Point d → Mat N) (x ξ : Point d) :
    p1dag C x ξ = (((2 * Real.pi : ℝ) : ℂ) * Complex.I) •
      ∑ j, (ξ j : ℂ) • C j x := rfl

theorem complexifyMatrix_readback (A : Matrix (Fin N) (Fin N) ℝ) (i k : Fin N) :
    complexifyMatrix A i k = (A i k : ℂ) := rfl

theorem complexifyCoefficients_readback
    (C : Fin d → Point d → Matrix (Fin N) (Fin N) ℝ)
    (j : Fin d) (x : Point d) (i k : Fin N) :
    complexifyCoefficients C j x i k = (C j x i k : ℂ) := rfl

theorem p1dag_from_real_coefficients
    (C : Fin d → Point d → Matrix (Fin N) (Fin N) ℝ) (x ξ : Point d) :
    p1dag (complexifyCoefficients C) x ξ =
      (((2 * Real.pi : ℝ) : ℂ) * Complex.I) •
        ∑ j, (ξ j : ℂ) • (C j x).map Complex.ofReal := rfl

theorem p1dag_zero (C : Fin d → Point d → Mat N) (x : Point d) :
    p1dag C x 0 = 0 := by simp [p1dag]

theorem inversePrincipal_at_zero (C : Fin d → Point d → Mat N) (x : Point d) :
    inversePrincipal C x 0 = 0 := by simp [inversePrincipal]

theorem inversePrincipal_at_nonzero (C : Fin d → Point d → Mat N)
    (x ξ : Point d) (hξ : ξ ≠ 0) :
    inversePrincipal C x ξ = (p1dag C x ξ)⁻¹ := by simp [inversePrincipal, hξ]

theorem inversePrincipal_adjugate (C : Fin d → Point d → Mat N)
    (x ξ : Point d) (hξ : ξ ≠ 0) :
    inversePrincipal C x ξ = (p1dag C x ξ).det⁻¹ • (p1dag C x ξ).adjugate := by
  rw [inversePrincipal_at_nonzero C x ξ hξ, Matrix.inv_def, Ring.inverse_eq_inv]

theorem q_of_frequency_cutoff_zero (C : Fin d → Point d → Mat N)
    (χ₁ r : Point d → ℝ) (x ξ : Point d) (hr : r ξ = 0) :
    q C χ₁ r x ξ = 0 := by simp [q, hr]

theorem q_at_zero (C : Fin d → Point d → Mat N)
    (χ₁ r : Point d → ℝ) (x : Point d) :
    q C χ₁ r x 0 = 0 := by simp [q, inversePrincipal]

theorem q_of_spatial_cutoff_zero (C : Fin d → Point d → Mat N)
    (χ₁ r : Point d → ℝ) (x ξ : Point d) (hχ : χ₁ x = 0) :
    q C χ₁ r x ξ = 0 := by simp [q, hχ]

theorem q_on_active_branch (C : Fin d → Point d → Mat N)
    (χ₁ r : Point d → ℝ) (x ξ : Point d) (hr : r ξ ≠ 0) (hξ : ξ ≠ 0) :
    q C χ₁ r x ξ = ((χ₁ x * r ξ : ℝ) : ℂ) • (p1dag C x ξ)⁻¹ := by
  simp [q, inversePrincipal, hr, hξ]

/-- The guarded definition equals the original cutoff-times-inverse formula
everywhere, including zero frequency. -/
theorem q_eq_original_formula (C : Fin d → Point d → Mat N)
    (χ₁ r : Point d → ℝ) (x ξ : Point d) :
    q C χ₁ r x ξ = ((χ₁ x * r ξ : ℝ) : ℂ) • (p1dag C x ξ)⁻¹ := by
  by_cases hr : r ξ = 0
  · simp [q, hr]
  · by_cases hξ : ξ = 0
    · subst ξ
      simp [q, inversePrincipal, p1dag_zero]
    · exact q_on_active_branch C χ₁ r x ξ hr hξ

theorem spatialPartial_readback (a : Point d → Point d → Mat N)
    (j : Fin d) (x ξ : Point d) :
    spatialPartial a j x ξ =
      fderiv ℝ (fun y ↦ a y ξ) x (EuclideanSpace.single j 1) := rfl

theorem b_readback (C : Fin d → Point d → Mat N) (C₀ : Point d → Mat N)
    (χ₁ r : Point d → ℝ) (x ξ : Point d) :
    b C C₀ χ₁ r x ξ =
      (∑ j, C j x * fderiv ℝ (fun y ↦ q C χ₁ r y ξ) x
        (EuclideanSpace.single j 1)) + C₀ x * q C χ₁ r x ξ := rfl

theorem b_of_frequency_cutoff_zero (C : Fin d → Point d → Mat N)
    (C₀ : Point d → Mat N) (χ₁ r : Point d → ℝ) (x ξ : Point d)
    (hr : r ξ = 0) : b C C₀ χ₁ r x ξ = 0 := by
  simp [b, spatialPartial, q, hr]

theorem matrixAction_coordinates (A : Mat N) (v : Fibre N) (i : Fin N) :
    matrixAction A v i = ∑ k, A i k * v k := rfl

theorem matrixAction_complexify (A : Matrix (Fin N) (Fin N) ℝ)
    (v : EuclideanSpace ℝ (Fin N)) :
    matrixAction (complexifyMatrix A) (complexifyVector v) =
      complexifyVector (Matrix.toEuclideanLin A v) := by
  ext i
  simp [matrixAction_coordinates, complexifyMatrix, complexifyVector,
    Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]

theorem fourierInput_readback (u : SchwartzMap (Point d) (Fibre N)) (ξ : Point d) :
    fourierInput u ξ =
      ∫ y : Point d, Complex.exp (((-2 * Real.pi * ⟪y, ξ⟫ : ℝ) : ℂ) * Complex.I) • u y := rfl

theorem fourierInput_eq_schwartzFourier (u : SchwartzMap (Point d) (Fibre N))
    (ξ : Point d) : fourierInput u ξ = (𝓕 u) ξ := by
  exact (Real.fourier_eq' (u : Point d → Fibre N) ξ).symm

theorem OpQ_readback (C : Fin d → Point d → Mat N) (χ₁ r : Point d → ℝ)
    (u : SchwartzMap (Point d) (Fibre N)) (x : Point d) :
    OpQ C χ₁ r u x =
      ∫ ξ : Point d, Complex.exp (((2 * Real.pi * ⟪x, ξ⟫ : ℝ) : ℂ) * Complex.I) •
        matrixAction (q C χ₁ r x ξ) (fourierInput u ξ) := rfl

theorem OpB_readback (C : Fin d → Point d → Mat N) (C₀ : Point d → Mat N)
    (χ₁ r : Point d → ℝ) (u : SchwartzMap (Point d) (Fibre N)) (x : Point d) :
    OpB C C₀ χ₁ r u x =
      ∫ ξ : Point d, Complex.exp (((2 * Real.pi * ⟪x, ξ⟫ : ℝ) : ℂ) * Complex.I) •
        matrixAction (b C C₀ χ₁ r x ξ) (fourierInput u ξ) := rfl

end I07FourierCore
