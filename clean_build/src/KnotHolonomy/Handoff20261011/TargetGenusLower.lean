import Mathlib.LinearAlgebra.QuadraticForm.Signature
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic

/-!
# Written ordinary Seifert-form algebra for the target convention

This file computes the genuine quadratic-form inertia of the matrix written in
handoff A.1--A.2.  It does not identify that matrix with the actual target knot's
geometric Seifert pairing, define a knot signature, or supply a signature bound
for arbitrary slice surfaces.  Those geometric bridges remain open.
-/
noncomputable section
open Matrix
set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace KnotHolonomy.Handoff20261011.TargetGenusLower

/-- Literal real matrix written in handoff A.1, without an assumed geometric pairing. -/
def writtenSeifertMatrix (m : ℕ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![-(m : ℝ), 0; -1, -(m : ℝ)]

/-- Literal ordinary symmetric matrix V + Vᵀ. -/
def writtenOrdinaryMatrix (m : ℕ) : Matrix (Fin 2) (Fin 2) ℝ :=
  writtenSeifertMatrix m + (writtenSeifertMatrix m).transpose

theorem writtenOrdinaryMatrix_eq (m : ℕ) :
    writtenOrdinaryMatrix m = !![-2 * (m : ℝ), -1; -1, -2 * (m : ℝ)] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [writtenOrdinaryMatrix, writtenSeifertMatrix] <;> ring

/-- Genuine Mathlib quadratic form of the written ordinary matrix. -/
def writtenOrdinaryQuadraticForm (m : ℕ) : QuadraticForm ℝ (Fin 2 → ℝ) :=
  (writtenOrdinaryMatrix m).toQuadraticForm'

theorem writtenOrdinaryQuadraticForm_apply (m : ℕ) (x : Fin 2 → ℝ) :
    writtenOrdinaryQuadraticForm m x =
      -2 * (m : ℝ) * ((x 0) ^ 2 + (x 1) ^ 2) - 2 * x 0 * x 1 := by
  simp [writtenOrdinaryQuadraticForm, writtenOrdinaryMatrix_eq,
    Matrix.toQuadraticForm', LinearMap.BilinMap.toQuadraticMap_apply,
    Matrix.toLinearMap₂'_apply, Fin.sum_univ_two]
  ring

/-- A strict negative coefficient plus a negative square gives the actual sign. -/
theorem writtenOrdinaryQuadraticForm_negative_decomposition (m : ℕ) (x : Fin 2 → ℝ) :
    writtenOrdinaryQuadraticForm m x =
      -(2 * (m : ℝ) - 1) * ((x 0) ^ 2 + (x 1) ^ 2) - (x 0 + x 1) ^ 2 := by
  rw [writtenOrdinaryQuadraticForm_apply]
  ring

/-- Negative definiteness for every nonzero vector; no eigenvalue sign is assumed. -/
theorem writtenOrdinaryQuadraticForm_negative (m : ℕ) (hm : 0 < m)
    (x : Fin 2 → ℝ) (hx : x ≠ 0) : writtenOrdinaryQuadraticForm m x < 0 := by
  have hmr : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hcoeff : 0 < 2 * (m : ℝ) - 1 := by linarith
  have hnorm : 0 < (x 0) ^ 2 + (x 1) ^ 2 := by
    by_cases hx0 : x 0 = 0
    · have hx1 : x 1 ≠ 0 := by
        intro hx1
        apply hx
        funext i
        fin_cases i <;> simp [hx0, hx1]
      simpa only [hx0, zero_pow (by decide : 2 ≠ 0), zero_add] using sq_pos_of_ne_zero hx1
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hx0) (sq_nonneg (x 1))
  have hproduct : 0 < (2 * (m : ℝ) - 1) * ((x 0) ^ 2 + (x 1) ^ 2) :=
    mul_pos hcoeff hnorm
  rw [writtenOrdinaryQuadraticForm_negative_decomposition]
  nlinarith [sq_nonneg (x 0 + x 1)]

/-- Negative definiteness is supplied to the actual Mathlib positive-definite predicate. -/
theorem neg_writtenOrdinaryQuadraticForm_posDef (m : ℕ) (hm : 0 < m) :
    (-writtenOrdinaryQuadraticForm m).PosDef := by
  intro x hx
  change 0 < -(writtenOrdinaryQuadraticForm m x)
  exact neg_pos.mpr (writtenOrdinaryQuadraticForm_negative m hm x hx)

/-- The positive inertia index of the genuine written quadratic form is zero. -/
theorem writtenOrdinaryQuadraticForm_sigPos (m : ℕ) (hm : 0 < m) :
    sigPos (writtenOrdinaryQuadraticForm m) = 0 := by
  have hnonpos : ∀ x ∈ (⊤ : Submodule ℝ (Fin 2 → ℝ)),
      writtenOrdinaryQuadraticForm m x ≤ 0 := by
    intro x _
    by_cases hx : x = 0
    · simp [hx]
    · exact (writtenOrdinaryQuadraticForm_negative m hm x hx).le
  have h := QuadraticForm.sigPos_add_finrank_le_of_nonpos
    (Q := writtenOrdinaryQuadraticForm m) hnonpos
  have hr : Module.finrank ℝ (⊤ : Submodule ℝ (Fin 2 → ℝ)) = 2 := by simp
  have hr' : Module.finrank ℝ (Fin 2 → ℝ) = 2 := by simp
  rw [hr, hr'] at h
  omega

/-- The entire two-dimensional space is genuinely negative definite. -/
theorem writtenOrdinaryQuadraticForm_sigNeg (m : ℕ) (hm : 0 < m) :
    sigNeg (writtenOrdinaryQuadraticForm m) = 2 := by
  have htop : ((-writtenOrdinaryQuadraticForm m).restrict
      (⊤ : Submodule ℝ (Fin 2 → ℝ))).PosDef := by
    intro x hx
    exact neg_writtenOrdinaryQuadraticForm_posDef m hm x
      (by simpa using hx)
  have hlower := le_sigNeg_of_negDef (writtenOrdinaryQuadraticForm m) htop
  have hupper := sigPos_le_finrank (-writtenOrdinaryQuadraticForm m)
  have hlower' : 2 ≤ sigNeg (writtenOrdinaryQuadraticForm m) := by simpa using hlower
  have hupper' : sigNeg (writtenOrdinaryQuadraticForm m) ≤ 2 := by
    simpa only [sigNeg, Module.finrank_pi, Module.finrank_self, Fintype.card_fin, mul_one]
      using hupper
  omega

/-- This is a computed quadratic-form signature, not a renamed knot invariant. -/
theorem writtenOrdinaryQuadraticForm_signature (m : ℕ) (hm : 0 < m) :
    (sigPos (writtenOrdinaryQuadraticForm m) : ℤ) -
      (sigNeg (writtenOrdinaryQuadraticForm m) : ℤ) = -2 := by
  rw [writtenOrdinaryQuadraticForm_sigPos m hm, writtenOrdinaryQuadraticForm_sigNeg m hm]
  norm_num

/-- At t = -1, det(V - tVᵀ) is the determinant of this same ordinary form. -/
theorem writtenOrdinaryMatrix_det (m : ℕ) :
    (writtenOrdinaryMatrix m).det = 4 * (m : ℝ) ^ 2 - 1 := by
  rw [writtenOrdinaryMatrix_eq, Matrix.det_fin_two]
  simp
  ring

theorem writtenOrdinaryMatrix_det_pos (m : ℕ) (hm : 0 < m) :
    0 < (writtenOrdinaryMatrix m).det := by
  have hmr : (1 : ℝ) ≤ m := by exact_mod_cast hm
  rw [writtenOrdinaryMatrix_det]
  nlinarith [sq_nonneg ((m : ℝ) - 1)]

end KnotHolonomy.Handoff20261011.TargetGenusLower