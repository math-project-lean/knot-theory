import KnotHolonomy.Dots.Development.SphereIntegration.TubeSourceFrame
import KnotHolonomy.Family.KnotNormalOrientation

/-! Exact oriented ambient determinant algebra in the actual knot frame.
These determinant statements do not yet assert a native measure formula. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function Metric Module
open scoped InnerProductSpace Manifold ContDiff

namespace KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Family.KnotNormalFrame KnotHolonomy.Family.KnotNormalTwoFrame
open KnotHolonomy.Family.KnotNormalOrientation KnotHolonomy.Family.KnotTubeMap

/-- Rows of four actual ambient vectors in the fixed Euclidean coordinates. -/
def tubeAmbientRows (V : Fin 4 → E4) : Matrix (Fin 4) (Fin 4) ℝ := fun i j => V i j

/-- Coordinates of those same vectors in the actual positively oriented frame. -/
def tubeFrameCoordinates (K : Representative) (s : Circle) (V : Fin 4 → E4) :
    Matrix (Fin 4) (Fin 4) ℝ := fun i j => (frameBasis K s).repr (V i) j

theorem tubeAmbientRows_factor (K : Representative) (s : Circle) (V : Fin 4 → E4) :
    tubeAmbientRows V = tubeFrameCoordinates K s V *
      rowFrame (ambientPosition K s) (unitTangent K s) (unitNormal K s) (secondNormal K s) := by
  ext i j
  change V i j = ∑ k : Fin 4, (frameBasis K s).repr (V i) k * fourFrame K s k j
  simp only [← frameBasis_apply]
  have h := congrArg (PiLp.projₗ (p := 2) (𝕜 := ℝ) (β := fun _ : Fin 4 => ℝ) j)
    ((frameBasis K s).sum_repr (V i))
  simp only [map_sum, map_smul, smul_eq_mul] at h
  exact h.symm

/-- The coordinate determinant is preserved because the actual ambient frame
has determinant +1, proved from its literal cofactor construction. -/
theorem tubeAmbientRows_det (K : Representative) (s : Circle) (V : Fin 4 → E4) :
    (tubeAmbientRows V).det = (tubeFrameCoordinates K s V).det := by
  rw [tubeAmbientRows_factor K s V, Matrix.det_mul, unitFrame_det, mul_one]

/-- The normal-block determinant cancels all radial rank-one corrections.
Arbitrary nonlongitudinal entries of the second row do not contribute. -/
theorem tubeJacobianMatrix_det (l x y a b c d : ℝ) :
    (Matrix.of ![![l, 0, l * x, l * y], ![a, b, c, d],
      ![-l ^ 3 * x, 0, l - l ^ 3 * x ^ 2, -l ^ 3 * x * y],
      ![-l ^ 3 * y, 0, -l ^ 3 * y * x, l - l ^ 3 * y ^ 2]]).det = l ^ 3 * b := by
  have h12 : Fin.succAbove (1 : Fin 4) (2 : Fin 3) = (3 : Fin 4) := by decide
  rw [Matrix.det_succ_column _ (1 : Fin 4)]
  norm_num [Fin.sum_univ_succ, Matrix.submatrix_apply, Matrix.det_fin_three, h12]
  ring

end KnotHolonomy.Dots.Development.SphereIntegration
