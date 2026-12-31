import KnotHolonomy.Dots.Development.SphereIntegration.NativeFrameOrientation
import KnotHolonomy.Dots.Development.SphereIntegration.TubeSignedOrientation
import KnotHolonomy.Dots.Development.SphereIntegration.TubeConeFrameMatrix

/-! Literal ordered native longitude/radial/angular cone vectors. Their
signed outward-first orientation is proved, including the true speed factor. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function Metric Module Manifold
open scoped InnerProductSpace Manifold ContDiff Matrix

namespace KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Dots.Development.ReferenceConnection
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotNormalTwoFrame
open KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotComplement

def nativeFrameCombination {K : Representative} {p : Complement K}
    (C : Matrix (Fin 3) (Fin 3) ℝ) (v : Fin 3 → TangentSpace (𝓡 3) p)
    (i : Fin 3) : TangentSpace (𝓡 3) p := ∑ j : Fin 3, C i j • v j

theorem nativeFrameCoordinateRows_combination (K : Representative) (z₀ : Circle)
    (p : Complement K) (C : Matrix (Fin 3) (Fin 3) ℝ)
    (v : Fin 3 → TangentSpace (𝓡 3) p) :
    nativeFrameCoordinateRows K z₀ p (nativeFrameCombination C v) =
      C * nativeFrameCoordinateRows K z₀ p v := by
  ext i j
  simp [nativeFrameCoordinateRows, nativeFrameCombination, Matrix.mul_apply, map_sum, map_smul]

theorem nativeOutwardFirstRows_det_combination (K : Representative) (z₀ : Circle)
    (p : Complement K) (C : Matrix (Fin 3) (Fin 3) ℝ)
    (v : Fin 3 → TangentSpace (𝓡 3) p) :
    (nativeOutwardFirstRows K p (nativeFrameCombination C v)).det =
      C.det * (nativeOutwardFirstRows K p v).det := by
  rw [nativeOutwardFirstRows_det K z₀, nativeFrameCoordinateRows_combination, Matrix.det_mul,
    nativeOutwardFirstRows_det K z₀]
  ring

theorem nativeTubeTangent_outward_rows (K : Representative) (x : nativeTubeSourceOpen K) :
    nativeOutwardFirstRows K (nativeTubeParam K x) (nativeTubeTangent K x) =
      tubeAmbientRows (tubeOrientedVectors K x.1.1 x.1.2 (tubeAngularTangent K (x : Source))) := by
  ext i j
  refine Fin.cases ?_ (fun i => ?_) i
  · rfl
  · change complementAmbientTangent K (nativeTubeParam K x) (nativeTubeTangent K x i) j = _
    rw [nativeTubeTangent_ambient]
    rfl

def nativeTubeConeFrame (K : Representative) (nu : ℝ) (x : nativeTubeSourceOpen K) :
    Fin 3 → TangentSpace (𝓡 3) (nativeTubeParam K x) :=
  nativeFrameCombination (tubeConeFrameRows K nu (x : Source)) (nativeTubeTangent K x)

theorem nativeTubeConeFrame_outward_det (K : Representative) {nu : ℝ} (hnu : nu ≠ 0)
    (x : nativeTubeSourceOpen K) :
    (nativeOutwardFirstRows K (nativeTubeParam K x) (nativeTubeConeFrame K nu x)).det =
      (nu / tubeLongitudinalSpeed K x.1.1) * nativeTubeSignedJacobian K (x : Source) := by
  rw [nativeTubeConeFrame, nativeOutwardFirstRows_det_combination K 1,
    tubeConeFrameRows_det K hnu x.property.2, nativeTubeTangent_outward_rows]
  rfl

theorem nativeTubeConeFrame_outward_det_pos (K : Representative) {nu : ℝ} (hnu : 0 < nu)
    (x : nativeTubeSourceOpen K) (hx : ‖x.1.2‖ ≤ innerRadius K) :
    0 < (nativeOutwardFirstRows K (nativeTubeParam K x) (nativeTubeConeFrame K nu x)).det := by
  rw [nativeTubeConeFrame_outward_det K hnu.ne']
  exact mul_pos (div_pos hnu (tubeLongitudinalSpeed_pos K _))
    (nativeTubeSignedJacobian_pos_inner K hx)

/-- The actual cone volume ratio times the signed ambient frame determinant
is exactly one, in the ordered longitude/radial/angular convention. -/
theorem nativeTubeConeFrame_volume_coefficient_one (K : Representative) {nu : ℝ}
    (hnu : 0 < nu) (z₀ : Circle) (x : nativeTubeSourceOpen K)
    (hx : ‖x.1.2‖ ≤ innerRadius K) :
    patchedConeVolumeRatio K nu z₀ (nativeTubeParam K x) *
      (nativeOutwardFirstRows K (nativeTubeParam K x) (nativeTubeConeFrame K nu x)).det = 1 := by
  rw [nativeTubeConeFrame_outward_det K hnu.ne']
  have hv := patchedConeVolumeRatio_mul_tubeJacobian K hnu z₀ x hx
  rw [tubeCartesianJacobian_eq_signed_inner K hx] at hv
  calc
    _ = (nu / tubeLongitudinalSpeed K x.1.1) *
        (patchedConeVolumeRatio K nu z₀ (nativeTubeParam K x) *
          nativeTubeSignedJacobian K (x : Source)) := by ring
    _ = (nu / tubeLongitudinalSpeed K x.1.1) * (tubeLongitudinalSpeed K x.1.1 / nu) := by rw [hv]
    _ = 1 := by field_simp [(tubeLongitudinalSpeed_pos K _).ne', hnu.ne']

end KnotHolonomy.Dots.Development.SphereIntegration
