import KnotHolonomy.Dots.Development.SphereIntegration.RadialCoordinates
import Mathlib.LinearAlgebra.Determinant

/-! The actual square radial-coordinate Jacobian is derived from the supplied
outward-first frame determinant. Its row/column transpose is explicit. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function MeasureTheory Metric
open scoped ContDiff Matrix

namespace KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Geometry

@[simp] theorem radialPart_single_zero (c : ℝ) :
    radialPart (Pi.single 0 c) = c := by simp [radialPart_apply]

@[simp] theorem radialPart_single_succ (i : Fin 3) (c : ℝ) :
    radialPart (Pi.single i.succ c) = 0 := by simp [radialPart_apply]

@[simp] theorem angularPart_single_zero (c : ℝ) :
    angularPart (Pi.single 0 c) = 0 := by
  ext i
  simp [angularPart_apply]

@[simp] theorem angularPart_single_succ (i : Fin 3) (c : ℝ) :
    angularPart (Pi.single i.succ c) = Pi.single i c := by
  ext j
  simp [angularPart_apply, Pi.single_apply]

/-- The derivative of the actual coordinate-valued radial map. -/
def radialCoordinateDerivative (y : R4) : R4 →L[ℝ] R4 :=
  ambientCoordinates.toContinuousLinearMap.comp (radialConeDerivative y)

theorem radialConeCoordinates_hasFDerivAt (y : R4) :
    HasFDerivAt radialConeCoordinates (radialCoordinateDerivative y) y :=
  ambientCoordinates.hasFDerivAt.comp y (radialCone_hasFDerivAt y)

/-- The literal standard-coordinate derivative matrix. -/
def radialJacobianMatrix (y : R4) : Matrix (Fin 4) (Fin 4) ℝ :=
  LinearMap.toMatrix' (radialCoordinateDerivative y).toLinearMap

/-- Frozen outward-first vectors are rows; actual derivative vectors are columns.
The radial scaling affects precisely the three angular columns. -/
theorem radialJacobianMatrix_eq (y : R4) :
    radialJacobianMatrix y =
      (OrientedSphereChart.outwardFirstFrame (angularPart y)).transpose *
        Matrix.diagonal ![1, radialPart y, radialPart y, radialPart y] := by
  ext i j
  change radialCoordinateDerivative y (Pi.single j 1) i = _
  simp only [radialCoordinateDerivative, ContinuousLinearMap.comp_apply]
  change radialConeDerivative y (Pi.single j 1) i = _
  refine Fin.cases ?_ (fun k => ?_) j
  · simp [radialConeDerivative, Matrix.mul_diagonal, Matrix.transpose_apply,
      OrientedSphereChart.outwardFirstFrame]
  · have hd : radialConeDerivative y (Pi.single k.succ 1) =
        radialPart y • fderiv ℝ OrientedSphereChart.ambientMap (angularPart y) (Pi.single k 1) := by
      simp only [radialConeDerivative, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
        angularPart_single_succ, ContinuousLinearMap.smulRight_apply, radialPart_single_succ,
        zero_smul, add_zero]
    rw [hd]
    fin_cases k <;>
      simp [Matrix.mul_diagonal, Matrix.transpose_apply,
        OrientedSphereChart.outwardFirstFrame, smul_eq_mul, mul_comm]

/-- The determinant is derived from the actual supplied sphere derivative, with
no assumed Jacobian or orientation certificate. -/
theorem radialJacobianMatrix_det (y : R4) :
    (radialJacobianMatrix y).det =
      radialPart y ^ 3 * (4 / (OrientedSphereChart.squaredRadius (angularPart y) + 4)) ^ 3 := by
  rw [radialJacobianMatrix_eq, Matrix.det_mul, Matrix.det_transpose,
    OrientedSphereChart.outwardFirstFrame_det, Matrix.det_diagonal]
  simp only [Fin.prod_univ_succ, Matrix.cons_val_zero, Matrix.cons_val_succ,
    Fin.prod_univ_zero, mul_one, one_mul]
  ring

/-- The genuine Frechet derivative determinant used by Mathlib change of variables. -/
theorem radialConeCoordinates_fderiv_det (y : R4) :
    (fderiv ℝ radialConeCoordinates y).det =
      radialPart y ^ 3 * (4 / (OrientedSphereChart.squaredRadius (angularPart y) + 4)) ^ 3 := by
  rw [(radialConeCoordinates_hasFDerivAt y).fderiv, ContinuousLinearMap.det,
    ← LinearMap.det_toMatrix']
  exact radialJacobianMatrix_det y

theorem radialConeCoordinates_fderiv_det_pos (y : R4) (hy : 0 < radialPart y) :
    0 < (fderiv ℝ radialConeCoordinates y).det := by
  rw [radialConeCoordinates_fderiv_det]
  exact mul_pos (pow_pos hy 3)
    (pow_pos (div_pos (by norm_num) (OrientedSphereChart.denominator_pos (angularPart y))) 3)

end KnotHolonomy.Dots.Development.SphereIntegration
