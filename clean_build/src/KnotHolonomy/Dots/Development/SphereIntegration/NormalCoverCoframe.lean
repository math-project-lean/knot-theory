import KnotHolonomy.Dots.Development.SingularAnalysis.NormalConeCover

/-! Actual normal coframe pullback and Cartesian covector coefficients under the integer angle map. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Function
open scoped InnerProductSpace ContDiff
namespace KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Family.KnotNormalTwoFrame
open KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone

/-- The radial form pulls back by the actual derivative because the actual map preserves the norm. -/
theorem normalCover_radialForm (n : ℕ) {z : E2} (hz : z ≠ 0) (u : E2) :
    radialForm (coverMap n z) (fderiv ℝ (coverMap n) z u) = radialForm z u := by
  have hd := (norm_hasFDerivAt (coverMap_ne_zero n hz)).comp z
    ((coverMap_contDiffAt n hz).differentiableAt (by simp)).hasFDerivAt
  have hd' : HasFDerivAt (fun w : E2 => ‖w‖)
      ((radialForm (coverMap n z)).comp (fderiv ℝ (coverMap n) z)) z := by
    simpa only [Function.comp_def, coverMap_norm] using hd
  exact congrArg (fun L : E2 →L[ℝ] ℝ => L u) (hd'.unique (norm_hasFDerivAt hz))

/-- The base coframe (r/n)dtheta pulls back exactly to the Euclidean unit angular form. -/
theorem normalCover_coneAngularForm {n : ℕ} (hn : n ≠ 0) {z : E2} (hz : z ≠ 0) (u : E2) :
    coneAngularForm (n : ℝ) (coverMap n z) (fderiv ℝ (coverMap n) z u) = angularForm z u := by
  rw [coneAngularForm_eq_thetaForm (coverMap_ne_zero n hz), smul_apply,
    coverMap_thetaForm n hz, coverMap_norm, thetaForm_eq hz,
    smul_apply]
  change (‖z‖ / (n : ℝ)) * ((n : ℝ) * (‖z‖⁻¹ * angularForm z u)) = _
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  field_simp

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Every genuine pulled covector has the exact radial/angular Euclidean expansion. -/
theorem normalCover_covector_expansion {n : ℕ} (hn : n ≠ 0) {z : E2} (hz : z ≠ 0)
    (a : E2 →L[ℝ] V) (u : E2) :
    a (fderiv ℝ (coverMap n) z u) =
      radialForm z u • a (radialUnit (coverMap n z)) +
      angularForm z u • a (coneAngularUnit (n : ℝ) (coverMap n z)) := by
  have he := congrArg a (cone_frame_expansion (by exact_mod_cast hn : (n : ℝ) ≠ 0)
    (coverMap_ne_zero n hz) (fderiv ℝ (coverMap n) z u))
  simpa only [map_add, map_smul, normalCover_radialForm n hz,
    normalCover_coneAngularForm hn hz] using he.symm

/-- First actual Cartesian covector coefficient, with the polar rotation written explicitly. -/
theorem normalCover_covector_cartesian_zero {n : ℕ} (hn : n ≠ 0) {z : E2} (hz : z ≠ 0)
    (a : E2 →L[ℝ] V) :
    a (fderiv ℝ (coverMap n) z (EuclideanSpace.single 0 1)) =
      (z 0 / ‖z‖) • a (radialUnit (coverMap n z)) -
      (z 1 / ‖z‖) • a (coneAngularUnit (n : ℝ) (coverMap n z)) := by
  rw [normalCover_covector_expansion hn hz]
  simp [radialForm_apply, angularForm_apply, inner_coordinates, radialUnit, angularUnit,
    quarterTurn, div_eq_mul_inv, mul_comm, sub_eq_add_neg]

/-- Second actual Cartesian coefficient, in the same positive normal orientation. -/
theorem normalCover_covector_cartesian_one {n : ℕ} (hn : n ≠ 0) {z : E2} (hz : z ≠ 0)
    (a : E2 →L[ℝ] V) :
    a (fderiv ℝ (coverMap n) z (EuclideanSpace.single 1 1)) =
      (z 1 / ‖z‖) • a (radialUnit (coverMap n z)) +
      (z 0 / ‖z‖) • a (coneAngularUnit (n : ℝ) (coverMap n z)) := by
  rw [normalCover_covector_expansion hn hz]
  simp [radialForm_apply, angularForm_apply, inner_coordinates, radialUnit, angularUnit,
    quarterTurn, div_eq_mul_inv, mul_comm]

end KnotHolonomy.Dots.Development.SphereIntegration
