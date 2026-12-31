import KnotHolonomy.Dots.Development.GaugeGeometry.TransportUniqueness
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Full SU2 invariants of an actual matrix parallel ODE on a convex time domain

No solution is assumed to be SU2-valued. The skew-Hermitian and trace-zero
coefficient identities imply preservation of the actual unitary and determinant
conditions, starting at the identity. This module is an ingredient for the actual
radial Picard construction, not an existence or parameter-regularity certificate.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Matrix Matrix.Norms.Elementwise
open Set Topology
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.BoundaryTransport
namespace KnotHolonomy.Dots.Development.FlatCorrespondence
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
attribute [local instance] LieRing.ofAssociativeRing

/-- Matrix product rule within the actual time domain, in the fixed elementwise norm. -/
theorem matrix_hasDerivWithinAt_mul {U V : ℝ → Matrix2} {dU dV : Matrix2} {S : Set ℝ} {t : ℝ}
    (hU : HasDerivWithinAt U dU S t) (hV : HasDerivWithinAt V dV S t) :
    HasDerivWithinAt (fun s => U s * V s) (dU * V t + U t * dV) S t := by
  apply hasDerivWithinAt_pi.mpr
  intro i
  apply hasDerivWithinAt_pi.mpr
  intro j
  have h0 := (hasDerivWithinAt_pi.mp (hasDerivWithinAt_pi.mp hU i) 0).mul
    (hasDerivWithinAt_pi.mp (hasDerivWithinAt_pi.mp hV 0) j)
  have h1 := (hasDerivWithinAt_pi.mp (hasDerivWithinAt_pi.mp hU i) 1).mul
    (hasDerivWithinAt_pi.mp (hasDerivWithinAt_pi.mp hV 1) j)
  convert h0.add h1 using 1
  · funext s
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Pi.add_apply, Pi.mul_apply]
  · simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.add_apply]
    ring

/-- Conjugate transpose commutes with actual within-domain real differentiation. -/
theorem matrix_hasDerivWithinAt_conjTranspose {U : ℝ → Matrix2} {dU : Matrix2} {S : Set ℝ} {t : ℝ}
    (hU : HasDerivWithinAt U dU S t) :
    HasDerivWithinAt (fun s => (U s)ᴴ) dUᴴ S t := by
  apply hasDerivWithinAt_pi.mpr
  intro i
  apply hasDerivWithinAt_pi.mpr
  intro j
  exact (hasDerivWithinAt_pi.mp (hasDerivWithinAt_pi.mp hU j) i).star

/-- The actual Gram matrix has zero derivative for the skew-Hermitian parallel ODE. -/
theorem matrix_parallelODE_gram_hasDerivWithinAt_zero
    {U : ℝ → Matrix2} {B : Matrix2} {S : Set ℝ} {t : ℝ} (hB : Bᴴ = -B)
    (hU : HasDerivWithinAt U (-(B * U t)) S t) :
    HasDerivWithinAt (fun s => (U s)ᴴ * U s) 0 S t := by
  have h := matrix_hasDerivWithinAt_mul (matrix_hasDerivWithinAt_conjTranspose hU) hU
  apply h.congr_deriv
  simp only [Matrix.conjTranspose_neg, Matrix.conjTranspose_mul, hB, mul_neg,
    neg_neg, mul_assoc, add_neg_cancel]

/-- The actual determinant has zero derivative for the traceless parallel ODE.
The proof is polynomial and assumes neither invertibility nor determinant preservation. -/
theorem matrix_parallelODE_det_hasDerivWithinAt_zero
    {U : ℝ → Matrix2} {B : Matrix2} {S : Set ℝ} {t : ℝ} (hB : Matrix.trace B = 0)
    (hU : HasDerivWithinAt U (-(B * U t)) S t) :
    HasDerivWithinAt (fun s => Matrix.det (U s)) 0 S t := by
  have h00 := hasDerivWithinAt_pi.mp (hasDerivWithinAt_pi.mp hU 0) 0
  have h01 := hasDerivWithinAt_pi.mp (hasDerivWithinAt_pi.mp hU 0) 1
  have h10 := hasDerivWithinAt_pi.mp (hasDerivWithinAt_pi.mp hU 1) 0
  have h11 := hasDerivWithinAt_pi.mp (hasDerivWithinAt_pi.mp hU 1) 1
  have hd := (h00.mul h11).sub (h01.mul h10)
  simp only [Matrix.det_fin_two]
  apply hd.congr_deriv
  have ht : B 0 0 + B 1 1 = 0 := by simpa only [Matrix.trace, Fin.sum_univ_two, Matrix.diag_apply] using hB
  have hb : B 1 1 = -B 0 0 := eq_neg_of_add_eq_zero_right ht
  simp only [Matrix.neg_apply, Matrix.mul_apply, Fin.sum_univ_two, hb]
  ring

/-- A genuine zero within-domain derivative gives equality on the actual convex time set. -/
theorem matrixODE_constant_of_zero_derivative {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {S : Set ℝ} (hS : Convex ℝ S) (f : ℝ → F)
    (hf : ∀ t ∈ S, HasDerivWithinAt f 0 S t) {a t : ℝ} (ha : a ∈ S) (ht : t ∈ S) : f t = f a := by
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hf
    (fun _ _ => (norm_zero : ‖(0 : F)‖ = 0).le) hS ha ht
  simpa only [zero_mul, norm_le_zero_iff, sub_eq_zero] using h

/-- Actual SU2 preservation, proved from the matrix ODE and identity initial value. -/
theorem matrix_parallelODE_mem_SU2
    {S : Set ℝ} (hS : Convex ℝ S) (B U : ℝ → Matrix2)
    (hB : ∀ t ∈ S, B t ∈ su2)
    (hU : ∀ t ∈ S, HasDerivWithinAt U (-(B t * U t)) S t)
    {a : ℝ} (ha : a ∈ S) (hinit : U a = 1) {t : ℝ} (ht : t ∈ S) : U t ∈ SU2 := by
  have hg := matrixODE_constant_of_zero_derivative hS (fun s => (U s)ᴴ * U s)
    (fun s hs => matrix_parallelODE_gram_hasDerivWithinAt_zero (hB s hs).1 (hU s hs)) ha ht
  have hd := matrixODE_constant_of_zero_derivative hS (fun s => Matrix.det (U s))
    (fun s hs => matrix_parallelODE_det_hasDerivWithinAt_zero (hB s hs).2 (hU s hs)) ha ht
  apply Matrix.mem_specialUnitaryGroup_iff.mpr
  constructor
  · apply Matrix.mem_unitaryGroup_iff'.mpr
    change (U t)ᴴ * U t = 1
    simpa only [hinit, Matrix.conjTranspose_one, mul_one] using hg
  · simpa only [hinit, Matrix.det_one] using hd

end KnotHolonomy.Dots.Development.FlatCorrespondence
