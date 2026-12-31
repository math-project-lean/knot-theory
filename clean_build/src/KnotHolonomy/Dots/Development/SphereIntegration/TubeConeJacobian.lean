import KnotHolonomy.Dots.Development.SphereIntegration.TubeConeCoordinates
import Mathlib.LinearAlgebra.Determinant

/-! Actual square Frechet Jacobian of the radial tube cone, in the literal
volume-preserving ambient coordinates. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000
open Set Function Filter Topology Metric Module Manifold
open scoped InnerProductSpace Manifold ContDiff Matrix

namespace KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Family.KnotNormalFrame KnotHolonomy.Family.KnotNormalTwoFrame
open KnotHolonomy.Family.KnotTubeMap

/-- The absolute actual Cartesian tube-frame determinant, prior to its
identification as a native pullback-measure density. -/
def tubeCartesianJacobian (K : Representative) (x : Source) : ℝ :=
  |(tubeAmbientRows (tubeOrientedVectors K x.1 x.2 (tubeAngularTangent K x))).det|

theorem tubeCartesianJacobian_nonneg (K : Representative) (x : Source) :
    0 ≤ tubeCartesianJacobian K x := abs_nonneg _

theorem tubeCartesianJacobian_formula (K : Representative) (x : Source) :
    tubeCartesianJacobian K x =
      |tubeLongitudinalSpeed K x.1 + ∑ i : Fin 2, tubeNormalSpeedCoefficient K x.1 i * x.2 i| /
        (1 + ‖x.2‖ ^ 2) ^ 2 := actualTube_cartesian_absJacobian_coefficients K x.1 x.2

theorem tubeCartesianJacobian_continuous (K : Representative) : Continuous (tubeCartesianJacobian K) := by
  change Continuous (fun x : Source =>
    |(tubeAmbientRows (tubeOrientedVectors K x.1 x.2 (tubeAngularTangent K x))).det|)
  simp_rw [tubeOrientedVectors_det]
  have hs : Continuous (fun x : Source => scale x.2) := scale_contDiff.continuous.comp continuous_snd
  have ht : Continuous (fun x : Source => unitTangent K x.1) :=
    (unitTangent_contMDiff K).continuous.comp continuous_fst
  have hw := (tubeAngularTangent_contMDiff K).continuous
  exact ((hs.pow 3).mul (ht.inner hw)).abs

@[simp] theorem tubeNormalCoordinates_single_zero (c : ℝ) :
    tubeNormalCoordinates (Pi.single 0 c) = 0 := by ext i; fin_cases i <;> simp

@[simp] theorem tubeNormalCoordinates_single_one (c : ℝ) :
    tubeNormalCoordinates (Pi.single 1 c) = 0 := by ext i; fin_cases i <;> simp

@[simp] theorem tubeNormalCoordinates_single_normal (i : Fin 2) (c : ℝ) :
    tubeNormalCoordinates (Pi.single i.succ.succ c) = EuclideanSpace.single i c := by
  ext j
  simp [tubeNormalCoordinates_apply, Pi.single_apply, PiLp.single_apply]

def tubeConeCoordinates (K : Representative) (y : R4) : R4 := ambientCoordinates (tubeCone K y)

def tubeConeCoordinateDerivative (K : Representative) (y : R4) : R4 →L[ℝ] R4 :=
  ambientCoordinates.toContinuousLinearMap.comp (tubeConeDerivative K y)

theorem tubeConeCoordinates_hasFDerivAt (K : Representative) (y : R4) :
    HasFDerivAt (tubeConeCoordinates K) (tubeConeCoordinateDerivative K y) y :=
  ambientCoordinates.hasFDerivAt.comp y (tubeCone_hasFDerivAt K y)

def tubeConeJacobianMatrix (K : Representative) (y : R4) : Matrix (Fin 4) (Fin 4) ℝ :=
  LinearMap.toMatrix' (tubeConeCoordinateDerivative K y).toLinearMap

theorem tubeConeJacobianMatrix_eq (K : Representative) (y : R4) :
    tubeConeJacobianMatrix K y =
      (tubeAmbientRows (tubeOrientedVectors K (Circle.exp (y 1)) (tubeNormalCoordinates y)
        (tubeAngularTangent K (Circle.exp (y 1), tubeNormalCoordinates y)))).transpose *
          Matrix.diagonal ![1, y 0, y 0, y 0] := by
  have h2 : tubeNormalCoordinates (Pi.single 2 1) = EuclideanSpace.single 0 1 :=
    tubeNormalCoordinates_single_normal (0 : Fin 2) 1
  have h3 : tubeNormalCoordinates (Pi.single 3 1) = EuclideanSpace.single 1 1 :=
    tubeNormalCoordinates_single_normal (1 : Fin 2) 1
  ext i j
  change tubeConeCoordinateDerivative K y (Pi.single j 1) i = _
  simp only [tubeConeCoordinateDerivative, ContinuousLinearMap.comp_apply]
  change tubeConeDerivative K y (Pi.single j 1) i = _
  fin_cases j <;>
    simp [tubeConeDerivative_apply, tubeAmbientRows, tubeOrientedVectors,
      Matrix.mul_diagonal, Matrix.transpose_apply, mul_comm, h2, h3]

theorem tubeConeJacobianMatrix_det (K : Representative) (y : R4) :
    (tubeConeJacobianMatrix K y).det = y 0 ^ 3 *
      (tubeAmbientRows (tubeOrientedVectors K (Circle.exp (y 1)) (tubeNormalCoordinates y)
        (tubeAngularTangent K (Circle.exp (y 1), tubeNormalCoordinates y)))).det := by
  rw [tubeConeJacobianMatrix_eq, Matrix.det_mul, Matrix.det_transpose, Matrix.det_diagonal]
  simp only [Fin.prod_univ_succ, Matrix.cons_val_zero, Matrix.cons_val_succ,
    Fin.prod_univ_zero, mul_one, one_mul]
  ring

/-- The genuine square derivative determinant factors into the ambient radial
cube and the exact actual Cartesian tube Jacobian. -/
theorem tubeConeCoordinates_abs_fderiv_det (K : Representative) (y : R4) :
    |(fderiv ℝ (tubeConeCoordinates K) y).det| =
      |y 0| ^ 3 * tubeCartesianJacobian K (Circle.exp (y 1), tubeNormalCoordinates y) := by
  rw [(tubeConeCoordinates_hasFDerivAt K y).fderiv, ContinuousLinearMap.det,
    ← LinearMap.det_toMatrix']
  change |(tubeConeJacobianMatrix K y).det| = _
  rw [tubeConeJacobianMatrix_det, abs_mul, abs_pow]
  rfl

end KnotHolonomy.Dots.Development.SphereIntegration
