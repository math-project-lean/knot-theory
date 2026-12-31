import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic

/-!
# The actual matrix jet identity for local Chern-Simons variation

The three cyclic triples are exactly `(0,1,2)`, `(1,2,0)`, `(2,0,1)`.
This is an identity for arbitrary actual 2×2 complex matrices. The jet
variation expression is algebraic; a separate module proves that it is
the actual time derivative for jointly C² connection coefficients.
-/

namespace KnotHolonomy.Analysis.ChernSimonsJet

abbrev CMatrix := Matrix (Fin 2) (Fin 2) ℂ
abbrev Triple := Fin 3 → CMatrix
abbrev DerivativeJet := Fin 3 → Fin 3 → CMatrix

/-- Explicit finite three-coordinate cyclic sum, fixing the orientation and sign. -/
def cyclicSum (f : Fin 3 → Fin 3 → Fin 3 → ℂ) : ℂ :=
  f 0 1 2 + f 1 2 0 + f 2 0 1

/-- Actual matrix curvature of the supplied first spatial jet. -/
def curvatureJet (A : Triple) (D : DerivativeJet) (j k : Fin 3) : CMatrix :=
  D j k - D k j + (A j * A k - A k * A j)

/-- The literal Chern-Simons density in the chosen three-coordinate orientation. -/
def densityJet (A : Triple) (D : DerivativeJet) : ℂ :=
  cyclicSum (fun i j k => Matrix.trace (A i * (D j k - D k j))) +
    2 * Matrix.trace (A 0 * (A 1 * A 2 - A 2 * A 1))

/-- The actual algebraic first variation expression obtained by product rules. -/
def variationJet (A B : Triple) (D E : DerivativeJet) : ℂ :=
  cyclicSum (fun i j k => Matrix.trace
    (B i * (D j k - D k j) + A i * (E j k - E k j))) +
    2 * Matrix.trace (B 0 * (A 1 * A 2 - A 2 * A 1) +
      A 0 * (B 1 * A 2 - A 2 * B 1) + A 0 * (A 1 * B 2 - B 2 * A 1))

/-- The actual algebraic spatial divergence of `tr(A_j B_k - A_k B_j)`. -/
def divergenceJet (A B : Triple) (D E : DerivativeJet) : ℂ :=
  cyclicSum (fun i j k => Matrix.trace
    (D i j * B k + A j * E i k - D i k * B j - A k * E i j))

/-- The exact local variation sign and coefficient, proved by actual matrix entry calculation. -/
theorem variationJet_identity (A B : Triple) (D E : DerivativeJet) :
    variationJet A B D E =
      2 * cyclicSum (fun i j k => Matrix.trace (B i * curvatureJet A D j k)) -
        divergenceJet A B D E := by
  simp only [variationJet, cyclicSum, curvatureJet, divergenceJet,
    Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two, Matrix.mul_apply,
    Matrix.add_apply, Matrix.sub_apply]
  ring

end KnotHolonomy.Analysis.ChernSimonsJet
