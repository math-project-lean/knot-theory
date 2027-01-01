import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01PolarJacobianMatrix
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
open Set Function Topology Filter
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone

def normalCoordinateCoverDerivative (n : ℕ) (z : E2) : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) :=
  (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).toLinearMap.comp
    ((fderiv ℝ (coverMap n) z).toLinearMap.comp
      (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm.toLinearMap)

def normalCoordinateAngleDerivative (ν : ℝ) : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) :=
  finTwoPairLinear.symm.toLinearMap.comp ((angleCover ν).toLinearMap.comp finTwoPairLinear.toLinearMap)

/-- Exact chain rule for the SAME retained radius-preserving normal cover.
This is solely off-axis, with the positive radius explicitly matched. -/
theorem originalCover_polar_coordinate_chain (n : ℕ) (p : ℝ × ℝ) (hp : 0 < p.1) :
    (normalCoordinateCoverDerivative n (polarPoint p)).comp (polarCoordinateDerivative p) =
      (polarCoordinateDerivative (angleCover (n : ℝ) p)).comp
        (normalCoordinateAngleDerivative (n : ℝ)) := by
  apply LinearMap.ext
  intro u
  simp only [normalCoordinateCoverDerivative,polarCoordinateDerivative,
    normalCoordinateAngleDerivative,LinearMap.comp_apply,LinearEquiv.coe_coe,
    LinearEquiv.symm_apply_apply,LinearEquiv.apply_symm_apply]
  apply congrArg (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ))
  have h := coverMap_fderiv_polar n hp (finTwoPairLinear u)
  rw [(coveredPolar_hasFDerivAt (n : ℝ) p).fderiv] at h
  exact h

theorem normalCoordinateCoverDerivative_det (n : ℕ) (z : E2) :
    (normalCoordinateCoverDerivative n z).det = (fderiv ℝ (coverMap n) z).toLinearMap.det :=
  LinearMap.det_conj _ _

theorem normalCoordinateAngleDerivative_det (ν : ℝ) :
    (normalCoordinateAngleDerivative ν).det = ν := by
  rw [show normalCoordinateAngleDerivative ν =
    finTwoPairLinear.symm.toLinearMap.comp ((angleCover ν).toLinearMap.comp
      finTwoPairLinear.symm.symm.toLinearMap) from rfl,LinearMap.det_conj]
  change ((LinearMap.id : ℝ →ₗ[ℝ] ℝ).prodMap (ν • (LinearMap.id : ℝ →ₗ[ℝ] ℝ))).det = ν
  rw [LinearMap.det_prodMap]
  simp

theorem originalCover_polar_determinant_chain (n : ℕ) (p : ℝ × ℝ) (hp : 0 < p.1) :
    (fderiv ℝ (coverMap n) (polarPoint p)).toLinearMap.det * (polarCoordinateDerivative p).det =
      (polarCoordinateDerivative (angleCover (n : ℝ) p)).det * (n : ℝ) := by
  have h := congrArg LinearMap.det (originalCover_polar_coordinate_chain n p hp)
  rw [LinearMap.det_comp,LinearMap.det_comp,normalCoordinateCoverDerivative_det,
    normalCoordinateAngleDerivative_det] at h
  exact h

/-- Exact determinant of the original radius-preserving cover, first in
its actual positive-radius polar parameterization. -/
theorem originalCover_det_at_polar (n : ℕ) (p : ℝ × ℝ) (hp : 0 < p.1) :
    (fderiv ℝ (coverMap n) (polarPoint p)).toLinearMap.det = (n : ℝ) := by
  have h := originalCover_polar_determinant_chain n p hp
  rw [polarCoordinateDerivative_det,polarCoordinateDerivative_det] at h
  change (fderiv ℝ (coverMap n) (polarPoint p)).toLinearMap.det * p.1 = p.1 * (n : ℝ) at h
  apply mul_right_cancel₀ hp.ne'
  exact h.trans (mul_comm p.1 (n : ℝ))

/-- SAME actual coverMap on every off-axis point, with no assertion that
its derivative exists on the branch axis. -/
theorem originalCover_det_off_axis (n : ℕ) (z : E2) (hz : z ≠ 0) :
    (fderiv ℝ (coverMap n) z).toLinearMap.det = (n : ℝ) := by
  have h := originalCover_det_at_polar n
    (‖z‖,(KnotHolonomy.Dots.Development.ReferenceConnection.normalComplexCLM z).arg)
    (norm_pos_iff.mpr hz)
  rwa [polarPoint_norm_arg] at h

theorem originalCover_det_positive (n : ℕ) (hn : 0 < n) (z : E2) (hz : z ≠ 0) :
    0 < (fderiv ℝ (coverMap n) z).toLinearMap.det := by
  rw [originalCover_det_off_axis n z hz]
  exact_mod_cast hn

#print axioms originalCover_det_off_axis
#print axioms originalCover_det_positive
#print axioms originalCover_polar_coordinate_chain
#print axioms normalCoordinateAngleDerivative_det
#print axioms originalCover_polar_determinant_chain
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
