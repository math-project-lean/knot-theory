import KnotHolonomy.Dots.Development.SphereIntegration.GramSchmidtOrientation
import KnotHolonomy.Dots.Development.SphereIntegration.NativeFrameOrientation
import KnotHolonomy.Dots.Development.SphereIntegration.PatchedConeCoframe
import KnotHolonomy.Dots.Development.SphereIntegration.PatchedConeCoordinateGram
import KnotHolonomy.Dots.Development.SphereIntegration.NativeMetricGramChange

/-! The existing native Gram-Schmidt frame has the actual positive sphere
orientation. This is derived from its literal coordinate differential. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function Metric Module Manifold
open scoped Matrix Manifold ContDiff

namespace KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Geometry KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement

theorem patchedConeFrame_coordinateRows (K : Representative) (nu : ℝ) (z₀ : Circle)
    (p : Complement K) :
    nativeFrameCoordinateRows K z₀ p (patchedConeFrame K nu z₀ p) =
      (complementFrameScale K z₀ p)⁻¹ • gsThreeNormalizedRows (patchedConeCoefficientBilin K nu z₀ p) := by
  ext i j
  simp only [nativeFrameCoordinateRows, patchedConeFrame, complementRoundFrame,
    smul_apply, map_smul, complementCoordinateFrame_velocity]
  rfl

theorem patchedConeFrame_coordinateRows_det_pos (K : Representative) {nu : ℝ} (hnu : nu ≠ 0)
    (z₀ : Circle) (p : Complement K) :
    0 < (nativeFrameCoordinateRows K z₀ p (patchedConeFrame K nu z₀ p)).det := by
  rw [patchedConeFrame_coordinateRows, Matrix.det_smul]
  exact mul_pos (pow_pos (inv_pos.mpr (complementFrameScale_pos K z₀ p)) _)
    (gsThreeNormalizedRows_det_pos _ (patchedConeCoefficientBilin_posDef K hnu z₀ p))

theorem patchedConeFrame_outward_det_pos (K : Representative) {nu : ℝ} (hnu : nu ≠ 0)
    (z₀ : Circle) (p : Complement K) :
    0 < (nativeOutwardFirstRows K p (patchedConeFrame K nu z₀ p)).det := by
  rw [nativeOutwardFirstRows_det K z₀]
  exact mul_pos (patchedConeFrame_coordinateRows_det_pos K hnu z₀ p)
    (chartDensity_pos _)

/-- The genuine ambient determinant of the actual normalized frame. -/
theorem patchedConeFrame_outward_det (K : Representative) (nu : ℝ) (z₀ : Circle)
    (p : Complement K) :
    (nativeOutwardFirstRows K p (patchedConeFrame K nu z₀ p)).det =
      (gsThreeNormalizedRows (patchedConeCoefficientBilin K nu z₀ p)).det := by
  rw [nativeOutwardFirstRows_det K z₀, patchedConeFrame_coordinateRows, Matrix.det_smul]
  simp only [Fintype.card_fin]
  change ((complementFrameScale K z₀ p)⁻¹ ^ 3 * _) * complementFrameScale K z₀ p ^ 3 = _
  have hs := (complementFrameScale_pos K z₀ p).ne'
  field_simp

/-- Its true round-coordinate matrix uses the original round-frame velocity. -/
theorem patchedConeFrame_roundCoordinateMatrix (K : Representative) (nu : ℝ)
    (z₀ : Circle) (p : Complement K) :
    nativeVectorCoordinateMatrix K z₀ p (patchedConeFrame K nu z₀ p) =
      (gsThreeNormalizedRows (patchedConeCoefficientBilin K nu z₀ p)).transpose := by
  ext i j
  simp only [nativeVectorCoordinateMatrix, patchedConeFrame, complementRoundVelocity_frame,
    Matrix.transpose_apply, gsThreeNormalizedRows]

/-- Metric volume of the positive native orthonormal frame is exactly one. -/
theorem patchedConeFrame_volume_coefficient_one (K : Representative) {nu : ℝ} (hnu : nu ≠ 0)
    (z₀ : Circle) (p : Complement K) :
    patchedConeVolumeRatio K nu z₀ p *
      (nativeOutwardFirstRows K p (patchedConeFrame K nu z₀ p)).det = 1 := by
  have hg : nativeVectorPatchedGram K nu p (patchedConeFrame K nu z₀ p) = 1 := by
    ext i j
    simp only [nativeVectorPatchedGram, patchedConeFrame_inner K hnu, Matrix.one_apply]
  have hd := nativeVectorPatchedGram_det K nu z₀ p (patchedConeFrame K nu z₀ p)
  rw [hg, Matrix.det_one, nativeVectorRoundGram_eq K z₀,
    patchedConeFrame_roundCoordinateMatrix, Matrix.det_mul, Matrix.det_transpose,
    Matrix.det_transpose] at hd
  have hr : patchedConeVolumeRatio K nu z₀ p ^ 2 = (patchedConeGram K nu z₀ p).det :=
    Real.sq_sqrt (patchedConeGram_det_pos K hnu z₀ p).le
  rw [patchedConeFrame_outward_det]
  have hp := mul_pos (patchedConeVolumeRatio_pos K hnu z₀ p)
    (gsThreeNormalizedRows_det_pos _ (patchedConeCoefficientBilin_posDef K hnu z₀ p))
  have he : (patchedConeVolumeRatio K nu z₀ p *
      (gsThreeNormalizedRows (patchedConeCoefficientBilin K nu z₀ p)).det) ^ 2 = 1 := by
    rw [mul_pow, hr]
    nlinarith [hd]
  nlinarith

end KnotHolonomy.Dots.Development.SphereIntegration
