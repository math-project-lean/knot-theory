import KnotHolonomy.Dots.Development.SphereIntegration.PatchedConeMeasure

/-! The actual metric in the genuine global complement coordinate frame.
The square-root determinant is derived from the proved conformal round frame
and equals exactly native round chart density times the intrinsic metric ratio. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function Metric Module Manifold
open scoped InnerProductSpace Manifold ContDiff Matrix

namespace KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Geometry KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement

def patchedConeCoordinateGram (K : Representative) (nu : ℝ) (z₀ : Circle) (p : Complement K) :
    Matrix (Fin 3) (Fin 3) ℝ := fun i j => patchedConeInner K nu p
      (complementCoordinateFrame K z₀ p (Pi.single i 1))
      (complementCoordinateFrame K z₀ p (Pi.single j 1))

/-- The actual coordinate tangent frame differs from the actual orthonormal
round frame by the positive, proved geometric scale. -/
theorem complementCoordinateFrame_eq_scale_round (K : Representative) (z₀ : Circle)
    (p : Complement K) (u : R3) :
    complementCoordinateFrame K z₀ p u = complementFrameScale K z₀ p • complementRoundFrame K z₀ p u := by
  rw [complementRoundFrame, smul_apply, smul_smul,
    mul_inv_cancel₀ (complementFrameScale_pos K z₀ p).ne', one_smul]

theorem patchedConeCoordinateGram_eq_scale (K : Representative) (nu : ℝ) (z₀ : Circle)
    (p : Complement K) :
    patchedConeCoordinateGram K nu z₀ p =
      (complementFrameScale K z₀ p ^ 2) • patchedConeGram K nu z₀ p := by
  ext i j
  change patchedConeInner K nu p _ _ = complementFrameScale K z₀ p ^ 2 * patchedConeGram K nu z₀ p i j
  rw [complementCoordinateFrame_eq_scale_round K z₀ p (Pi.single i 1),
    complementCoordinateFrame_eq_scale_round K z₀ p (Pi.single j 1),
    patchedConeInner_smul_left, patchedConeInner_smul_right, patchedConeGram_apply]
  ring

theorem patchedConeCoordinateGram_det (K : Representative) (nu : ℝ) (z₀ : Circle)
    (p : Complement K) :
    (patchedConeCoordinateGram K nu z₀ p).det =
      complementFrameScale K z₀ p ^ 6 * (patchedConeGram K nu z₀ p).det := by
  rw [patchedConeCoordinateGram_eq_scale, Matrix.det_smul]
  simp only [Fintype.card_fin]
  ring

/-- Literal coordinate sqrt(det g), with the true native round chart Jacobian.
The determinant is of the constructed native metric, not a chosen density. -/
theorem patchedConeCoordinateGram_sqrt_det (K : Representative) (nu : ℝ) (z₀ : Circle)
    (p : Complement K) :
    Real.sqrt (patchedConeCoordinateGram K nu z₀ p).det =
      chartDensity (complementCoordinates K z₀ p) * patchedConeVolumeRatio K nu z₀ p := by
  rw [patchedConeCoordinateGram_det,
    Real.sqrt_mul (pow_nonneg (complementFrameScale_pos K z₀ p).le 6)]
  have he : complementFrameScale K z₀ p ^ 6 = (complementFrameScale K z₀ p ^ 3) ^ 2 := by ring
  rw [he, Real.sqrt_sq (pow_nonneg (complementFrameScale_pos K z₀ p).le 3)]
  rfl

end KnotHolonomy.Dots.Development.SphereIntegration
