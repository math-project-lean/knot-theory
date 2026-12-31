import KnotHolonomy.Dots.Development.FlatCorrespondence.MatrixODEInvariants

/-! Actual interval integrating-factor uniqueness, retaining the full SU2 matrix frame. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped Matrix Matrix.Norms.Elementwise
open Set Topology
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.BoundaryTransport
namespace KnotHolonomy.Dots.Development.FlatCorrespondence
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
attribute [local instance] LieRing.ofAssociativeRing

/-- The literal matrix integrating factor has zero actual derivative on the time domain. -/
theorem matrixODE_integratingFactor_hasDerivWithinAt_zero
    {U V : ℝ → Matrix2} {B : Matrix2} {S : Set ℝ} {t : ℝ} (hB : Bᴴ = -B)
    (hU : HasDerivWithinAt U (-(B * U t)) S t)
    (hV : HasDerivWithinAt V (-(B * V t)) S t) :
    HasDerivWithinAt (fun s => (U s)ᴴ * V s) 0 S t := by
  have h := matrix_hasDerivWithinAt_mul (matrix_hasDerivWithinAt_conjTranspose hU) hV
  apply h.congr_deriv
  simp only [Matrix.conjTranspose_neg, Matrix.conjTranspose_mul, hB, mul_neg,
    neg_neg, mul_assoc, add_neg_cancel]

/-- Actual zero-initial matrix solutions vanish, using the genuine full unitary frame. -/
theorem matrixODE_zero_solution {S : Set ℝ} (hS : Convex ℝ S)
    (B U V : ℝ → Matrix2) (hB : ∀ t ∈ S, B t ∈ su2)
    (hU : ∀ t ∈ S, HasDerivWithinAt U (-(B t * U t)) S t)
    (hunit : ∀ t ∈ S, U t ∈ SU2)
    (hV : ∀ t ∈ S, HasDerivWithinAt V (-(B t * V t)) S t)
    {a : ℝ} (ha : a ∈ S) (hzero : V a = 0) {t : ℝ} (ht : t ∈ S) : V t = 0 := by
  have hc := matrixODE_constant_of_zero_derivative hS (fun s => (U s)ᴴ * V s)
    (fun s hs => matrixODE_integratingFactor_hasDerivWithinAt_zero (hB s hs).1 (hU s hs) (hV s hs)) ha ht
  have hp : (U t)ᴴ * V t = 0 := by simpa only [hzero, mul_zero] using hc
  have hu : U t * (U t)ᴴ = 1 := (hunit t ht).1.2
  have hm := congrArg (fun A : Matrix2 => U t * A) hp
  simpa only [← mul_assoc, hu, one_mul, mul_zero] using hm

/-- Genuine interval uniqueness for the matrix equation among all actual matrix solutions. -/
theorem matrixODE_solution_unique {S : Set ℝ} (hS : Convex ℝ S)
    (B U V : ℝ → Matrix2) (hB : ∀ t ∈ S, B t ∈ su2)
    (hU : ∀ t ∈ S, HasDerivWithinAt U (-(B t * U t)) S t)
    (hunit : ∀ t ∈ S, U t ∈ SU2)
    (hV : ∀ t ∈ S, HasDerivWithinAt V (-(B t * V t)) S t)
    {a : ℝ} (ha : a ∈ S) (hinit : V a = U a) {t : ℝ} (ht : t ∈ S) : V t = U t := by
  apply sub_eq_zero.mp
  refine matrixODE_zero_solution hS B U (fun s => V s - U s) hB hU hunit ?_ ha ?_ ht
  · intro s hs
    apply ((hV s hs).sub (hU s hs)).congr_deriv
    simp only [mul_sub, neg_sub]
    abel
  · rw [hinit, sub_self]

end KnotHolonomy.Dots.Development.FlatCorrespondence
