import KnotHolonomy.Dots.Development.HolonomyPerturbation.CurveHolonomy
import KnotHolonomy.Dots.Development.GaugeGeometry.ManifoldGauge
import KnotHolonomy.Dots.Development.RepresentationDeformation.ParabolicNormalization

/-! Actual endpoint covariance of the constructed nonflat transport. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise
open Set Topology unitInterval Manifold Bundle
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.BoundaryTransport
open KnotHolonomy.Dots.Development.FlatCorrespondence
open KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.Dots.Development.RepresentationDeformation
namespace KnotHolonomy.Dots.Development.HolonomyPerturbation
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology

/-- Actual product differentiation verifies the gauge-transformed ODE with
the established minus-logarithmic-derivative convention. -/
theorem matrixGaugeCandidate_hasDerivWithinAt (G : ℝ → SU2) (U : ℝ → Matrix2)
    (D B : Matrix2) (R : Matrix2) {S : Set ℝ} {t : ℝ}
    (hG : HasDerivWithinAt (fun s => (G s : Matrix2)) D S t)
    (hU : HasDerivWithinAt U (-(B * U t)) S t) :
    HasDerivWithinAt (fun s => (G s : Matrix2) * U s * R)
      (-(((G t : Matrix2) * B * ((G t)⁻¹ : SU2) -
        D * ((G t)⁻¹ : SU2)) * ((G t : Matrix2) * U t * R))) S t := by
  have hp := matrix_hasDerivWithinAt_mul (matrix_hasDerivWithinAt_mul hG hU)
    (hasDerivWithinAt_const t S R)
  apply hp.congr_deriv
  have hi : (((G t)⁻¹ : SU2) : Matrix2) * (G t : Matrix2) = 1 := by
    change (((G t)⁻¹ * G t : SU2) : Matrix2) = 1
    simp
  simp only [mul_zero, add_zero, sub_mul, add_mul, mul_neg, neg_mul, mul_assoc]
  simp only [← mul_assoc (((G t)⁻¹ : SU2) : Matrix2) (G t : Matrix2), hi, one_mul]
  noncomm_ring

/-- Endpoint covariance for actual continuous matrix coefficients and an actual
differentiable full-SU2 gauge path. Existence is supplied by the construction,
not by the covariance hypothesis. -/
theorem nonflatMatrixHolonomy_gauge (B C : MatrixTimePath)
    (hB : ∀ t, B t ∈ su2) (hC : ∀ t, C t ∈ su2) (G : ℝ → SU2) (D : ℝ → Matrix2)
    (hG : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun s => (G s : Matrix2)) (D t) (Icc (0 : ℝ) 1) t)
    (hcoef : ∀ t ∈ Icc (0 : ℝ) 1,
      matrixTimeExtend C t = (G t : Matrix2) * matrixTimeExtend B t * ((G t)⁻¹ : SU2) -
        D t * ((G t)⁻¹ : SU2)) :
    nonflatMatrixHolonomy C hC = G 1 * nonflatMatrixHolonomy B hB * (G 0)⁻¹ := by
  let V : ℝ → Matrix2 := fun t => (G t : Matrix2) * nonflatMatrixTransport B hB t * ((G 0)⁻¹ : SU2)
  have hv0 : V 0 = 1 := by
    dsimp [V]
    rw [nonflatMatrixTransport_initial, mul_one]
    change ((G 0 * (G 0)⁻¹ : SU2) : Matrix2) = 1
    simp
  have hV : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt V (-(matrixTimeExtend C t * V t)) (Icc (0 : ℝ) 1) t := by
    intro t ht
    rw [hcoef t ht]
    exact matrixGaugeCandidate_hasDerivWithinAt G (nonflatMatrixTransport B hB)
      (D t) (matrixTimeExtend B t) (((G 0)⁻¹ : SU2) : Matrix2)
      (hG t ht) (nonflatMatrixTransport_hasDerivWithinAt B hB ht)
  apply Subtype.ext
  exact (nonflatMatrixTransport_unique C hC V hv0 hV (by norm_num)).symm

/-- Real trace is invariant when the actual gauge values at the two endpoints
agree. This retains the full original SU2 endpoint throughout. -/
theorem nonflatMatrixHolonomy_trace_gauge (B C : MatrixTimePath)
    (hB : ∀ t, B t ∈ su2) (hC : ∀ t, C t ∈ su2) (G : ℝ → SU2) (D : ℝ → Matrix2)
    (hG : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun s => (G s : Matrix2)) (D t) (Icc (0 : ℝ) 1) t)
    (hcoef : ∀ t ∈ Icc (0 : ℝ) 1,
      matrixTimeExtend C t = (G t : Matrix2) * matrixTimeExtend B t * ((G t)⁻¹ : SU2) -
        D t * ((G t)⁻¹ : SU2)) (hclosed : G 1 = G 0) :
    (Matrix.trace (nonflatMatrixHolonomy C hC : Matrix2)).re =
      (Matrix.trace (nonflatMatrixHolonomy B hB : Matrix2)).re := by
  rw [nonflatMatrixHolonomy_gauge B C hB hC G D hG hcoef, hclosed]
  exact congrArg Complex.re (matrix_trace_conjugation (G 0) (nonflatMatrixHolonomy B hB))

end KnotHolonomy.Dots.Development.HolonomyPerturbation
