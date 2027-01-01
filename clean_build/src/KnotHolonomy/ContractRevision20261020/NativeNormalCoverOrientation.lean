import KnotHolonomy.ContractRevision20261020.NativeFourDimensionalNormalJacobian

/-! Signed Jacobians of the SAME original radius-preserving angle cover.
The sign is derived from its actual polar derivatives, in the original
ordered normal and ambient coordinates. This supplies orientation
transport for the full-cover Hodge calculation; an absolute Jacobian
alone would not determine that sign. -/
noncomputable section
open Set Function
open scoped Topology ContDiff BigOperators Matrix
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.ContractRevision20261020.NativeNormalCoverOrientation
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.ReferenceConnection
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open NativeNormalCoverJacobian NativeFourDimensionalNormalJacobian

private theorem sourceFrameDet_map (L : E2 →L[ℝ] E2) (u v : E2) :
    sourceFrameDet (L u) (L v) = L.det * sourceFrameDet u v := by
  have hb (w : Fin 2 → E2) :
      (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.det w = sourceFrameDet (w 0) (w 1) := by
    simp only [Module.Basis.det_apply, Module.Basis.toMatrix_apply,
      OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr,
      sourceFrameDet, Matrix.det_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  have h := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.det_comp L.toLinearMap (![u,v] : Fin 2 → E2)
  simpa only [hb,Function.comp_apply,Matrix.cons_val_zero,Matrix.cons_val_one,
    ContinuousLinearMap.det,ContinuousLinearMap.coe_coe] using h

theorem actualCoverMap_fderiv_radial (nu : ℕ) (p : ℝ × ℝ) (hp : 0 < p.1) :
    fderiv ℝ (coverMap nu) (polarPoint p) (circlePoint (Circle.exp p.2)) =
      circlePoint (Circle.exp ((nu : ℝ) * p.2)) := by
  have h := coverMap_fderiv_polar nu hp (1,0)
  rw [(coveredPolar_hasFDerivAt (nu : ℝ) p).fderiv] at h
  simpa only [polarDerivative_apply,ContinuousLinearMap.comp_apply,angleCover_apply,
    mul_zero,mul_one,zero_smul,one_smul,add_zero] using h

theorem actualCoverMap_fderiv_angular (nu : ℕ) (p : ℝ × ℝ) (hp : 0 < p.1) :
    fderiv ℝ (coverMap nu) (polarPoint p) (p.1 • sourceAngularVelocity p.2) =
      (p.1 * (nu : ℝ)) • sourceAngularVelocity ((nu : ℝ) * p.2) := by
  have h := coverMap_fderiv_polar nu hp (0,1)
  rw [(coveredPolar_hasFDerivAt (nu : ℝ) p).fderiv] at h
  simpa only [polarDerivative_apply,ContinuousLinearMap.comp_apply,angleCover_apply,
    mul_zero,mul_one,zero_smul,zero_add,quarterTurn_circle] using h

/-- Exact signed two-dimensional derivative determinant, including degree
zero as an algebraic case. Positive degrees therefore preserve orientation. -/
theorem actualCoverMap_det_fderiv (nu : ℕ) (z : E2) (hz : z ≠ 0) :
    (fderiv ℝ (coverMap nu) z).det = (nu : ℝ) := by
  let p : ℝ × ℝ := (‖z‖,(normalComplexCLM z).arg)
  have hp : 0 < p.1 := norm_pos_iff.mpr hz
  have hpz : polarPoint p = z := polarPoint_norm_arg z
  have h := sourceFrameDet_map (fderiv ℝ (coverMap nu) (polarPoint p))
    (circlePoint (Circle.exp p.2)) (p.1 • sourceAngularVelocity p.2)
  rw [actualCoverMap_fderiv_radial nu p hp,actualCoverMap_fderiv_angular nu p hp,
    source_radial_angular_det,source_radial_angular_det,hpz] at h
  apply mul_right_cancel₀ (ne_of_gt hp)
  exact h.symm.trans (mul_comm _ _)

theorem actualCoverMap_det_fderiv_pos (nu : ℕ) (hnu : 0 < nu) (z : E2) (hz : z ≠ 0) :
    0 < (fderiv ℝ (coverMap nu) z).det := by
  rw [actualCoverMap_det_fderiv nu z hz]
  exact_mod_cast hnu

/-- Same sign in the literal ordered four coordinates: the two actual
tangential coordinates are unchanged by the original normal cover. -/
theorem actualNormalUniformizing_det_fderiv (nu : ℕ) (z : Model 4)
    (hz : ASDGeometry.normalProjection z ≠ 0) :
    (fderiv ℝ (ASDGeometry.normalUniformizingCoordinates nu) z).det = (nu : ℝ) := by
  have he : (actualNormalDerivativeMatrix nu z).det =
      (fderiv ℝ (ASDGeometry.normalUniformizingCoordinates nu) z).det :=
    LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
      (fderiv ℝ (ASDGeometry.normalUniformizingCoordinates nu) z).toLinearMap
  rw [← he,actualNormalDerivativeMatrix_block nu z hz,actualNormalBlock_det]
  have hn : (actualCoverDerivativeMatrix nu (ASDGeometry.normalProjection z)).det =
      (fderiv ℝ (coverMap nu) (ASDGeometry.normalProjection z)).det :=
    LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis _
  rw [hn,actualCoverMap_det_fderiv nu _ hz]

theorem actualNormalUniformizing_det_fderiv_pos (nu : ℕ) (hnu : 0 < nu) (z : Model 4)
    (hz : ASDGeometry.normalProjection z ≠ 0) :
    0 < (fderiv ℝ (ASDGeometry.normalUniformizingCoordinates nu) z).det := by
  rw [actualNormalUniformizing_det_fderiv nu z hz]
  exact_mod_cast hnu

#print axioms actualCoverMap_det_fderiv
#print axioms actualNormalUniformizing_det_fderiv
#print axioms actualNormalUniformizing_det_fderiv_pos

end KnotHolonomy.ContractRevision20261020.NativeNormalCoverOrientation
