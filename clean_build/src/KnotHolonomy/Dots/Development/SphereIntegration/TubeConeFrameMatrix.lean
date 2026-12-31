import KnotHolonomy.Dots.Development.SphereIntegration.TubeProductConeMetric

/-! Literal coefficient determinant of the ordered longitude, radial, angular
cone frame. The positive actual longitudinal speed is retained. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function Metric Module Manifold
open scoped InnerProductSpace Manifold ContDiff Matrix

namespace KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotNormalTwoFrame
open KnotHolonomy.Family.KnotTubeMap
open KnotHolonomy.Dots.Development.SingularAnalysis

theorem normalCovector_coordinate_sum (a : E2 →L[ℝ] ℝ) (u : E2) :
    (∑ j : Fin 2, a (EuclideanSpace.single j 1) * u j) = a u := by
  have hu : (∑ j : Fin 2, u j • EuclideanSpace.single j (1 : ℝ)) = u := by
    ext j
    fin_cases j <;> simp [Fin.sum_univ_succ]
  have h := congrArg a hu
  simpa only [map_sum, map_smul, smul_eq_mul, mul_comm] using h

def normalConeFrameRows (nu : ℝ) (z : E2) : Matrix (Fin 2) (Fin 2) ℝ :=
  ![fun j => NormalCone.radialUnit z j, fun j => NormalCone.coneAngularUnit nu z j]

theorem normalCone_coframe_mul_frame {nu : ℝ} (hnu : nu ≠ 0) {z : E2} (hz : z ≠ 0) :
    NormalCone.coframeMatrix nu z * (normalConeFrameRows nu z).transpose = 1 := by
  have hr (u : E2) : NormalCone.radialForm z (EuclideanSpace.single 0 1) * u 0 +
      NormalCone.radialForm z (EuclideanSpace.single 1 1) * u 1 = NormalCone.radialForm z u := by
    simpa only [Fin.sum_univ_two] using normalCovector_coordinate_sum (NormalCone.radialForm z) u
  have ha (u : E2) : NormalCone.coneAngularForm nu z (EuclideanSpace.single 0 1) * u 0 +
      NormalCone.coneAngularForm nu z (EuclideanSpace.single 1 1) * u 1 = NormalCone.coneAngularForm nu z u := by
    simpa only [Fin.sum_univ_two] using normalCovector_coordinate_sum (NormalCone.coneAngularForm nu z) u
  ext i j
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply]
  fin_cases i <;> fin_cases j
  · change NormalCone.radialForm z (EuclideanSpace.single 0 1) * NormalCone.radialUnit z 0 +
      NormalCone.radialForm z (EuclideanSpace.single 1 1) * NormalCone.radialUnit z 1 = 1
    rw [hr, NormalCone.radialForm_radialUnit hz]
  · change NormalCone.radialForm z (EuclideanSpace.single 0 1) * NormalCone.coneAngularUnit nu z 0 +
      NormalCone.radialForm z (EuclideanSpace.single 1 1) * NormalCone.coneAngularUnit nu z 1 = 0
    rw [hr, NormalCone.radialForm_coneAngularUnit]
  · change NormalCone.coneAngularForm nu z (EuclideanSpace.single 0 1) * NormalCone.radialUnit z 0 +
      NormalCone.coneAngularForm nu z (EuclideanSpace.single 1 1) * NormalCone.radialUnit z 1 = 0
    rw [ha, NormalCone.coneAngularForm_radialUnit]
  · change NormalCone.coneAngularForm nu z (EuclideanSpace.single 0 1) * NormalCone.coneAngularUnit nu z 0 +
      NormalCone.coneAngularForm nu z (EuclideanSpace.single 1 1) * NormalCone.coneAngularUnit nu z 1 = 1
    rw [ha, NormalCone.coneAngularForm_coneAngularUnit hnu hz]

theorem normalConeFrameRows_det {nu : ℝ} (hnu : nu ≠ 0) {z : E2} (hz : z ≠ 0) :
    (normalConeFrameRows nu z).det = nu := by
  have hd := congrArg Matrix.det (normalCone_coframe_mul_frame hnu hz)
  rw [Matrix.det_mul, Matrix.det_transpose, NormalCone.coframeMatrix_det nu hz, Matrix.det_one] at hd
  calc
    (normalConeFrameRows nu z).det = nu * (nu⁻¹ * (normalConeFrameRows nu z).det) := by
      rw [← mul_assoc, mul_inv_cancel₀ hnu, one_mul]
    _ = nu := by rw [hd, mul_one]

def tubeConeFrameRows (K : Representative) (nu : ℝ) (x : Source) : Matrix (Fin 3) (Fin 3) ℝ :=
  ![![ (tubeLongitudinalSpeed K x.1)⁻¹, 0, 0],
    ![0, NormalCone.radialUnit x.2 0, NormalCone.radialUnit x.2 1],
    ![0, NormalCone.coneAngularUnit nu x.2 0, NormalCone.coneAngularUnit nu x.2 1]]

theorem tubeConeFrameRows_det (K : Representative) {nu : ℝ} (hnu : nu ≠ 0)
    {x : Source} (hx : x.2 ≠ 0) :
    (tubeConeFrameRows K nu x).det = nu / tubeLongitudinalSpeed K x.1 := by
  rw [tubeConeFrameRows, Matrix.det_fin_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, mul_zero, zero_mul, sub_zero, add_zero]
  change (tubeLongitudinalSpeed K x.1)⁻¹ * _ * _ -
    (tubeLongitudinalSpeed K x.1)⁻¹ * _ * _ = _
  calc
    _ = (tubeLongitudinalSpeed K x.1)⁻¹ * (normalConeFrameRows nu x.2).det := by
      simp only [normalConeFrameRows, Matrix.det_fin_two, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      ring
    _ = nu / tubeLongitudinalSpeed K x.1 := by rw [normalConeFrameRows_det hnu hx]; ring

theorem tubeConeFrameRows_det_pos (K : Representative) {nu : ℝ} (hnu : 0 < nu)
    {x : Source} (hx : x.2 ≠ 0) : 0 < (tubeConeFrameRows K nu x).det := by
  rw [tubeConeFrameRows_det K hnu.ne' hx]
  exact div_pos hnu (tubeLongitudinalSpeed_pos K x.1)

end KnotHolonomy.Dots.Development.SphereIntegration
