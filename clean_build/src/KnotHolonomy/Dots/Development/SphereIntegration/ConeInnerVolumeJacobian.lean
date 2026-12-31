import KnotHolonomy.Dots.Development.SphereIntegration.NativeTubeDerivativeBridge
import KnotHolonomy.Dots.Development.SphereIntegration.TubeConeSourceDeterminant
import KnotHolonomy.Dots.Development.SphereIntegration.PatchedConeMeasure

/-! Exact inner product-cone volume density from the actual native tangent
and metric determinants. The angular knot speed is retained literally. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function Metric Module Manifold
open scoped InnerProductSpace Manifold ContDiff Matrix

namespace KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Geometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Family.KnotNormalTwoFrame KnotHolonomy.Family.KnotTubeMap
open KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Dots.Development.ReferenceConnection

theorem nativeTubeTangent_patchedGram_inner (K : Representative) (nu : ℝ)
    (x : nativeTubeSourceOpen K) (hx : ‖x.1.2‖ ≤ innerRadius K) :
    nativeVectorPatchedGram K nu (nativeTubeParam K x) (nativeTubeTangent K x) =
      tubeConeSourceGram K nu (x : Source) := by
  ext i j
  exact nativeTubeTangent_patched_inner K nu x hx i j

/-- The actual relative Gram determinant on the inner tube has exactly the
product-cone determinant after multiplying by the true round Jacobian squared. -/
theorem patchedConeGram_inner_det (K : Representative) (nu : ℝ) (z₀ : Circle)
    (x : nativeTubeSourceOpen K) (hx : ‖x.1.2‖ ≤ innerRadius K) :
    tubeCartesianJacobian K (x : Source) ^ 2 *
      (patchedConeGram K nu z₀ (nativeTubeParam K x)).det =
        tubeLongitudinalSpeed K x.1.1 ^ 2 * nu⁻¹ ^ 2 := by
  have h := nativeVectorPatchedGram_det K nu z₀ (nativeTubeParam K x) (nativeTubeTangent K x)
  rw [nativeTubeTangent_patchedGram_inner K nu x hx, nativeTubeTangent_roundGram,
    tubeRoundSourceGram_det, tubeConeSourceGram_det K nu (x : Source) x.property.2] at h
  exact h.symm

/-- Exact positive inner Cartesian volume density. Both factors on the left
come from the actual native metric and actual round tube change of variables. -/
theorem patchedConeVolumeRatio_mul_tubeJacobian (K : Representative) {nu : ℝ}
    (hnu : 0 < nu) (z₀ : Circle) (x : nativeTubeSourceOpen K)
    (hx : ‖x.1.2‖ ≤ innerRadius K) :
    patchedConeVolumeRatio K nu z₀ (nativeTubeParam K x) * tubeCartesianJacobian K (x : Source) =
      tubeLongitudinalSpeed K x.1.1 / nu := by
  have hs : patchedConeVolumeRatio K nu z₀ (nativeTubeParam K x) ^ 2 =
      (patchedConeGram K nu z₀ (nativeTubeParam K x)).det :=
    Real.sq_sqrt (patchedConeGram_det_pos K hnu.ne' z₀ _).le
  have hd := patchedConeGram_inner_det K nu z₀ x hx
  have he : (patchedConeVolumeRatio K nu z₀ (nativeTubeParam K x) *
      tubeCartesianJacobian K (x : Source)) ^ 2 =
      (tubeLongitudinalSpeed K x.1.1 / nu) ^ 2 := by
    rw [mul_pow, hs, div_eq_mul_inv, mul_pow]
    exact (mul_comm _ _).trans hd
  exact (sq_eq_sq₀ (mul_nonneg (patchedConeVolumeRatio_pos K hnu.ne' z₀ _).le
    (tubeCartesianJacobian_nonneg K _))
      (div_nonneg (tubeLongitudinalSpeed_pos K _).le hnu.le)).mp he

end KnotHolonomy.Dots.Development.SphereIntegration
