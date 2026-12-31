import KnotHolonomy.Dots.Development.FlatCorrespondence.DiagonalExponentialCalculus
import KnotHolonomy.Dots.Development.GaugeGeometry.ManifoldMatrixCalculus

/-! Actual baseline-preserving diagonal phase adjustment of a full parallel
frame. The new coefficient is constructed in the existing tangent-form carrier,
and its parallel PDE is derived with the original sign convention. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise
open Set Topology Manifold
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.Dots.Development.BoundaryTransport
namespace KnotHolonomy.Dots.Development.FlatCorrespondence
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H' : Type*} [TopologicalSpace H'] (I : ModelWithCorners ℝ E H')
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M]

/-- Multiply the original full frame on the right by the actual positive
diagonal SU2 exponential. -/
def phaseAdjustedFrame (U : M → SU2) (φ : M → ℝ) (x : M) : SU2 :=
  U x * Family.SU2Characters.meridian (φ x)

/-- The constructed phase adjustment subtracts the literal native scalar
derivative times H from the original tangent coefficient. -/
def phaseAdjustedForm (A : TangentMatrixForm I (M := M)) (φ : M → ℝ) :
    TangentMatrixForm I (M := M) := fun x => A x - (mvfderiv I φ x).smulRight H

/-- Genuine smoothness of the full phase-adjusted frame. -/
theorem phaseAdjustedFrame_contMDiff (U : M → SU2) (φ : M → ℝ)
    (hU : ContMDiff I 𝓘(ℝ, Matrix2) ∞ (fun x => (U x : Matrix2)))
    (hφ : ContMDiff I 𝓘(ℝ, ℝ) ∞ φ) :
    ContMDiff I 𝓘(ℝ, Matrix2) ∞ (fun x => (phaseAdjustedFrame U φ x : Matrix2)) :=
  matrix_contMDiff_mul I hU (meridianMatrix_contDiff.comp_contMDiff hφ)

/-- A zero phase leaves the original full frame exactly unchanged. -/
theorem phaseAdjustedFrame_of_zero (U : M → SU2) (φ : M → ℝ) {x : M} (hφ : φ x = 0) :
    phaseAdjustedFrame U φ x = U x := by simp [phaseAdjustedFrame, hφ]

/-- With the derived initial axis symmetry, the constructed adjusted frame
solves the genuine native equation for phaseAdjustedForm. -/
theorem phaseAdjustedFrame_mvfderiv [I.Boundaryless]
    (A : TangentMatrixForm I (M := M)) (U : M → SU2) (φ : M → ℝ) {x : M}
    (hU : MDifferentiableAt I 𝓘(ℝ, Matrix2) (fun y => (U y : Matrix2)) x)
    (hφ : MDifferentiableAt I 𝓘(ℝ, ℝ) φ x)
    (hH : (U x : Matrix2) * H = H * (U x : Matrix2))
    (hPDE : ∀ v : TangentSpace I x,
      mvfderiv I (fun y => (U y : Matrix2)) x v = -(A x v * (U x : Matrix2)))
    (v : TangentSpace I x) :
    mvfderiv I (fun y => (phaseAdjustedFrame U φ y : Matrix2)) x v =
      -(phaseAdjustedForm I A φ x v * (phaseAdjustedFrame U φ x : Matrix2)) := by
  have hR : MDifferentiableAt I 𝓘(ℝ, Matrix2)
      (fun y => (Family.SU2Characters.meridian (φ y) : Matrix2)) x :=
    (meridianMatrix_contDiff.differentiable (by simp)).comp_mdifferentiableAt hφ
  change mvfderiv I (fun y => (U y : Matrix2) * (Family.SU2Characters.meridian (φ y) : Matrix2)) x v = _
  rw [matrix_mvfderiv_mul_apply I v hU hR, hPDE, meridianMatrix_mvfderiv I hφ v]
  change -(A x v * (U x : Matrix2)) * (Family.SU2Characters.meridian (φ x) : Matrix2) +
      (U x : Matrix2) * (mvfderiv I φ x v • (H * (Family.SU2Characters.meridian (φ x) : Matrix2))) =
    -((A x v - mvfderiv I φ x v • H) * ((U x : Matrix2) * (Family.SU2Characters.meridian (φ x) : Matrix2)))
  rw [Algebra.mul_smul_comm, ← mul_assoc (U x : Matrix2) H, hH]
  simp only [neg_mul, mul_assoc, sub_mul, Algebra.smul_mul_assoc, neg_sub]
  abel

end KnotHolonomy.Dots.Development.FlatCorrespondence
