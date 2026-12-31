import KnotHolonomy.Dots.Development.ImmersedCobordism.StrongPuncturedImmersion
import KnotHolonomy.Family.KnotNormalOrientation

/-! # Actual Jacobian orientation of the radial normal-form charts -/
noncomputable section
open Set Function Filter Manifold
open scoped Topology ContDiff Manifold NNReal
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Family.KnotNormalFrame hiding E4
open KnotHolonomy.Family.KnotNormalTwoFrame hiding E2
open KnotHolonomy.Family.KnotNormalOrientation

/-- The actual Euclidean-coordinate derivative of the radial tube. -/
theorem radialAmbient_fderiv_zero_apply (K : Representative) (z : Circle) (a ε : ℝ) (v : E4) :
    fderiv ℝ (radialAmbient K z a ε) 0 v =
      (ε * v 0) • ambientPosition K z +
        a • (v 1 • angularTangent K z + normalDirections K z (radialCoordinates v).2.2) := by
  rw [radialAmbient, fderiv_comp 0
    ((radialTube_contDiff K z a ε).differentiable (by simp) _) radialCoordinates.differentiableAt,
    map_zero, radialCoordinates.fderiv]
  exact radialTube_fderiv_zero K z a ε (radialCoordinates v)

/-- Its determinant is computed from the actual oriented knot normal frame,
rather than inferred from the name of the radial coordinate. -/
theorem radialAmbient_jacobian (K : Representative) (z : Circle) (a ε : ℝ) :
    LinearMap.det (fderiv ℝ (radialAmbient K z a ε) 0).toLinearMap =
      ε * a ^ 3 * ‖angularTangent K z‖ := by
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis]
  have hm : LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
      (fderiv ℝ (radialAmbient K z a ε) 0).toLinearMap =
      (Matrix.diagonal ![ε, a, a, a] *
        rowFrame (ambientPosition K z) (angularTangent K z) (unitNormal K z) (secondNormal K z)).transpose := by
    ext i j
    rw [LinearMap.toMatrix_apply]
    change (fderiv ℝ (radialAmbient K z a ε) 0 ((EuclideanSpace.basisFun (Fin 4) ℝ) j)) i = _
    rw [radialAmbient_fderiv_zero_apply, EuclideanSpace.basisFun_apply]
    have hn0 : ∀ v : E4, (radialCoordinates v).2.2 0 = v 2 := fun _ => rfl
    have hn1 : ∀ v : E4, (radialCoordinates v).2.2 1 = v 3 := fun _ => rfl
    rw [normalDirections_apply, hn0, hn1]
    fin_cases j <;> simp [Matrix.transpose_apply, Matrix.diagonal_mul, rowFrame]
  rw [hm, Matrix.det_transpose, Matrix.det_mul, Matrix.det_diagonal, tangentFrame_det]
  simp only [Fin.prod_univ_succ, Matrix.cons_val_zero, Matrix.cons_val_succ, Fin.prod_univ_zero, mul_one]
  ring

/-- At the outer end the inward radial parameter reverses standard ambient orientation. -/
theorem outer_radialAmbient_jacobian_neg (K : Representative) (z : Circle) :
    LinearMap.det (fderiv ℝ (radialAmbient K z 1 (-1)) 0).toLinearMap < 0 := by
  rw [radialAmbient_jacobian]
  have hp := norm_pos_iff.mpr (angularTangent_ne_zero K z)
  nlinarith

/-- At the inner coordinate sphere the retained-side radial parameter has positive
standard ambient Jacobian before the positive local straightening is applied. -/
theorem inner_radialAmbient_jacobian_pos (z : Circle) {r : ℝ} (hr : 0 < r) :
    0 < LinearMap.det (fderiv ℝ (radialAmbient unknotRepresentative z r 1) 0).toLinearMap := by
  rw [radialAmbient_jacobian]
  exact mul_pos (by positivity) (norm_pos_iff.mpr (angularTangent_ne_zero _ _))

/-- The actual inner normal-form parameterization remains positive after the
already proved positive ambient straightening. This is a determinant statement
in the fixed standard E4 orientation; incoming boundary reversal is separate. -/
theorem inner_normal_form_jacobian_pos (d : ImmersedDisk K) (z : Circle) :
    0 < LinearMap.det (fderiv ℝ
      ((punctureGeometry d).chart ∘ radialAmbient unknotRepresentative z (punctureGeometry d).radius 1)
      0).toLinearMap := by
  let g := punctureGeometry d
  have hsource : radialAmbient unknotRepresentative z g.radius 1 0 ∈ g.chart.source := by
    apply g.chart_ball
    rw [Metric.mem_closedBall, dist_zero_right, radialAmbient_norm]
    simp [abs_of_pos g.radius_pos]
  rw [fderiv_comp 0 (g.smooth.differentiable (by simp) _)
    ((radialAmbient_contDiff unknotRepresentative z g.radius 1).differentiable (by simp) _)]
  change 0 < LinearMap.det ((fderiv ℝ g.chart _).toLinearMap.comp
    (fderiv ℝ (radialAmbient unknotRepresentative z g.radius 1) 0).toLinearMap)
  rw [LinearMap.det_comp]
  exact mul_pos (g.positive _ hsource) (inner_radialAmbient_jacobian_pos z g.radius_pos)

end KnotHolonomy.Dots.Development.ImmersedCobordism
