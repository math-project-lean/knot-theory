import KnotHolonomy.Handoff20261011.IntegralHurewiczSphereLocalOrientation

/-!
# Outward determinant of the same actual stereographic inverse everywhere

The explicit derivative of the original inverse chart has outward frame
determinant 16 / (norm_sq + 4)^2 at every original plane point. The coordinate
order is exactly e0, e1; the original norm and original inverse chart remain.
-/
noncomputable section
open CategoryTheory ContinuousMap Metric Set
open scoped Topology InnerProductSpace
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

namespace KnotHolonomy.Handoff20261011.IntegralHurewiczSphereChartOrientation
open IntegralHurewiczSphereEquator IntegralHurewiczSphereLocalOrientation
open TargetLinkingGaussMap (E3 Sphere2)

theorem northPlane_norm_sq_coordinatesZ (w : NorthEquatorPlaneZ) :
    ‖w‖ ^ 2 = (w : E3) 0 ^ 2 + (w : E3) 1 ^ 2 := by
  have hw := (northEquatorPlane_mem_iff (w : E3)).mp w.property
  change ‖(w : E3)‖ ^ 2 = _
  rw [EuclideanSpace.real_norm_sq_eq]
  simp [Fin.sum_univ_succ, hw]

theorem northInverse_denominator_posZ (w : NorthEquatorPlaneZ) : 0 < ‖w‖ ^ 2 + 4 := by
  positivity

/-- The literal derivative obtained by differentiating the original norm-square formula. -/
def northChartDerivativeZ (w : NorthEquatorPlaneZ) : NorthEquatorPlaneZ →L[ℝ] E3 :=
  (‖w‖ ^ 2 + 4)⁻¹ •
    ((4 : ℝ) • NorthEquatorPlaneZ.subtypeL +
      (2 • innerSL ℝ w).smulRight (-(standardNorthPoleZ : E3))) +
    (-((‖w‖ ^ 2 + 4) ^ 2)⁻¹ • (2 • innerSL ℝ w)).smulRight
      ((4 : ℝ) • (w : E3) + (‖w‖ ^ 2 - 4) • (-(standardNorthPoleZ : E3)))

theorem northChartInverseE3Z_hasFDerivAt_everywhere (w : NorthEquatorPlaneZ) :
    HasFDerivAt northChartInverseE3Z (northChartDerivativeZ w) w := by
  have hnorm := (hasStrictFDerivAt_norm_sq w).hasFDerivAt
  have hinv := (hasDerivAt_inv (ne_of_gt (northInverse_denominator_posZ w))).comp_hasFDerivAt w
    (hnorm.add_const 4)
  have hlinear := (NorthEquatorPlaneZ.subtypeL.hasFDerivAt (x := w)).const_smul (4 : ℝ)
  have hbody := hlinear.add ((hnorm.sub_const 4).smul_const (-(standardNorthPoleZ : E3)))
  exact hinv.smul hbody

theorem northChartDerivativeZ_coordinate (w : NorthEquatorPlaneZ) (j : Fin 2) (i : Fin 3) :
    northChartDerivativeZ w (northEquatorVectorZ j) i =
      (4 / (‖w‖ ^ 2 + 4)) * (northEquatorVectorZ j : E3) i -
        (8 * (w : E3) j.castSucc / (‖w‖ ^ 2 + 4) ^ 2) *
          ((w : E3) i + 2 * (standardNorthPoleZ : E3) i) := by
  have hj : innerSL ℝ w (northEquatorVectorZ j) = (w : E3) j.castSucc := by
    change inner ℝ (w : E3) (EuclideanSpace.basisFun (Fin 3) ℝ j.castSucc) = _
    rw [real_inner_comm, EuclideanSpace.basisFun_inner]
  have hd := ne_of_gt (northInverse_denominator_posZ w)
  simp only [northChartDerivativeZ, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.smulRight_apply, hj, nsmul_eq_mul]
  change (‖w‖ ^ 2 + 4)⁻¹ *
      (4 * (northEquatorVectorZ j : E3) i + 2 * (w : E3) j.castSucc * (-(standardNorthPoleZ : E3) i)) +
      (-((‖w‖ ^ 2 + 4) ^ 2)⁻¹ * (2 * (w : E3) j.castSucc)) *
        (4 * (w : E3) i + (‖w‖ ^ 2 - 4) * (-(standardNorthPoleZ : E3) i)) = _
  field_simp [hd]
  ring

/-- Outward position and derivatives of the same inverse chart in the fixed native basis. -/
def northInverseOutwardFrameZ (w : NorthEquatorPlaneZ) : Matrix (Fin 3) (Fin 3) ℝ :=
  ![fun i => northChartInverseE3Z w i,
    fun i => fderiv ℝ northChartInverseE3Z w (northEquatorVectorZ 0) i,
    fun i => fderiv ℝ northChartInverseE3Z w (northEquatorVectorZ 1) i]

theorem northChartInverseE3Z_coordinate (w : NorthEquatorPlaneZ) (i : Fin 3) :
    northChartInverseE3Z w i =
      ((‖w‖ ^ 2 + 4)⁻¹) *
        (4 * (w : E3) i + (4 - ‖w‖ ^ 2) * (standardNorthPoleZ : E3) i) := by
  change ((‖w‖ ^ 2 + 4)⁻¹ •
    ((4 : ℝ) • (w : E3) + (‖w‖ ^ 2 - 4) • (-(standardNorthPoleZ : E3)))) i = _
  change (‖w‖ ^ 2 + 4)⁻¹ *
    (4 * (w : E3) i + (‖w‖ ^ 2 - 4) * (-(standardNorthPoleZ : E3) i)) = _
  ring

/-- Exact determinant in the original E3 norm, for every actual chart point. -/
theorem northInverseOutwardFrameZ_det (w : NorthEquatorPlaneZ) :
    (northInverseOutwardFrameZ w).det = 16 / (‖w‖ ^ 2 + 4) ^ 2 := by
  have hw := (northEquatorPlane_mem_iff (w : E3)).mp w.property
  have hs := northPlane_norm_sq_coordinatesZ w
  change ‖(w : E3)‖ ^ 2 = (w : E3) 0 ^ 2 + (w : E3) 1 ^ 2 at hs
  have hd := ne_of_gt (northInverse_denominator_posZ w)
  unfold northInverseOutwardFrameZ
  rw [(northChartInverseE3Z_hasFDerivAt_everywhere w).fderiv]
  simp only [Matrix.det_fin_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, northChartInverseE3Z_coordinate, northChartDerivativeZ_coordinate]
  norm_num [standardNorthPoleZ, northEquatorVectorZ, EuclideanSpace.basisFun_apply, hw]
  field_simp [hd]
  rw [hs]
  ring

/-- The original stereographic coordinate order is outward-positive everywhere in its full domain. -/
theorem northInverseOutwardFrameZ_det_pos (w : NorthEquatorPlaneZ) :
    0 < (northInverseOutwardFrameZ w).det := by
  rw [northInverseOutwardFrameZ_det]
  exact div_pos (by norm_num) (sq_pos_of_pos (northInverse_denominator_posZ w))

end KnotHolonomy.Handoff20261011.IntegralHurewiczSphereChartOrientation
