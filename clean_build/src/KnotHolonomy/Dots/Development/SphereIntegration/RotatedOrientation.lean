import KnotHolonomy.Dots.Development.SphereIntegration.RotatedChart

/-! The actual derivative frame of the rotated sphere chart has the same
positive outward-first determinant. This separately records the orientation
information that the positive surface measure alone cannot distinguish. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function MeasureTheory Metric Module
open scoped Matrix ContDiff

namespace KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Geometry KnotHolonomy.Unknotting.KnotType

def rotatedAmbientMap (p : S3) (x : R3) : E4 := rotatedChart p x

theorem rotatedAmbientMap_fderiv (p : S3) (x : R3) :
    fderiv ℝ (rotatedAmbientMap p) x = (poleRotation p).toContinuousLinearMap.comp
      (fderiv ℝ OrientedSphereChart.ambientMap x) := by
  have hd := (poleRotation p).toContinuousLinearMap.hasFDerivAt.comp x
    ((OrientedSphereChart.ambientMap_contDiff.differentiable (by simp) x).hasFDerivAt)
  exact hd.fderiv

/-- The actual ambient SO(4) map in explicit ordinary coordinate functions. -/
def poleRotationCoordinates (p : S3) : R4 →ₗ[ℝ] R4 :=
  ambientCoordinates.toLinearEquiv.toLinearMap.comp
    ((poleRotation p).toLinearMap.comp ambientCoordinates.symm.toLinearEquiv.toLinearMap)

theorem poleRotationCoordinates_det (p : S3) : (poleRotationCoordinates p).det = 1 := by
  exact (LinearMap.det_conj (poleRotation p).toLinearMap
    ambientCoordinates.toLinearEquiv).trans (poleRotation_det p)

theorem poleRotationCoordinates_mulVec (p : S3) (v : E4) :
    (LinearMap.toMatrix' (poleRotationCoordinates p)).mulVec (ambientCoordinates v) =
      ambientCoordinates (poleRotation p v) := by
  rw [LinearMap.toMatrix'_mulVec]
  change ambientCoordinates (poleRotation p (ambientCoordinates.symm (ambientCoordinates v))) = _
  rw [ambientCoordinates.symm_apply_apply]

/-- Literal row frame: outward normal first, followed by the actual three
coordinate derivatives of the rotated map. -/
def rotatedOutwardFirstFrame (p : S3) (x : R3) : Matrix (Fin 4) (Fin 4) ℝ :=
  fun i j => ![rotatedAmbientMap p x j,
    fderiv ℝ (rotatedAmbientMap p) x (Pi.single 0 1) j,
    fderiv ℝ (rotatedAmbientMap p) x (Pi.single 1 1) j,
    fderiv ℝ (rotatedAmbientMap p) x (Pi.single 2 1) j] i

/-- The transpose makes explicit the relationship between literal row frames
and the coordinate matrix acting on ambient column vectors. -/
theorem rotatedOutwardFirstFrame_transpose (p : S3) (x : R3) :
    (rotatedOutwardFirstFrame p x).transpose =
      LinearMap.toMatrix' (poleRotationCoordinates p) *
        (OrientedSphereChart.outwardFirstFrame x).transpose := by
  ext i j
  have h (v : E4) := congrArg (fun y : R4 => y i) (poleRotationCoordinates_mulVec p v)
  fin_cases j
  · change poleRotation p (OrientedSphereChart.ambientMap x) i =
      (LinearMap.toMatrix' (poleRotationCoordinates p)).mulVec
        (ambientCoordinates (OrientedSphereChart.ambientMap x)) i
    exact (h (OrientedSphereChart.ambientMap x)).symm
  all_goals
    change fderiv ℝ (rotatedAmbientMap p) x (Pi.single _ 1) i =
      (LinearMap.toMatrix' (poleRotationCoordinates p)).mulVec
        (ambientCoordinates (fderiv ℝ OrientedSphereChart.ambientMap x (Pi.single _ 1))) i
    rw [rotatedAmbientMap_fderiv]
    exact (h (fderiv ℝ OrientedSphereChart.ambientMap x (Pi.single _ 1))).symm

/-- The actual oriented coordinate sign survives moving the omitted pole. -/
theorem rotatedOutwardFirstFrame_det (p : S3) (x : R3) :
    (rotatedOutwardFirstFrame p x).det = chartDensity x := by
  rw [← Matrix.det_transpose, rotatedOutwardFirstFrame_transpose, Matrix.det_mul,
    LinearMap.det_toMatrix', poleRotationCoordinates_det, one_mul, Matrix.det_transpose]
  exact OrientedSphereChart.outwardFirstFrame_det x

theorem rotatedOutwardFirstFrame_det_pos (p : S3) (x : R3) :
    0 < (rotatedOutwardFirstFrame p x).det := by
  rw [rotatedOutwardFirstFrame_det]
  exact chartDensity_pos x

end KnotHolonomy.Dots.Development.SphereIntegration
