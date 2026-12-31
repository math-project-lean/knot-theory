import KnotHolonomy.Dots.Development.SingularAnalysis.NormalConeDuality

/-! Genuine derivatives of the moving cone frame. In particular the nonzero
1/r frame bracket is derived rather than suppressed. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
open scoped InnerProductSpace ContDiff

namespace KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone
open KnotHolonomy.Dots.SharedGeometry

/-- Actual Cartesian derivative of the radial unit field. -/
def radialDerivative (z : E2) : E2 →L[ℝ] E2 :=
  ‖z‖⁻¹ • (ContinuousLinearMap.id ℝ E2 - (radialForm z).smulRight (radialUnit z))

theorem radialDerivative_apply (z u : E2) :
    radialDerivative z u = ‖z‖⁻¹ • (u - radialForm z u • radialUnit z) := rfl

theorem radialUnit_hasFDerivAt {z : E2} (hz : z ≠ 0) :
    HasFDerivAt radialUnit (radialDerivative z) z := by
  have hi := (hasDerivAt_inv (norm_ne_zero_iff.mpr hz)).comp_hasFDerivAt z (norm_hasFDerivAt hz)
  have h := hi.smul (hasFDerivAt_id z)
  convert h using 1
  · rfl
  · apply ContinuousLinearMap.ext
    intro u
    simp [radialDerivative_apply, radialUnit, smul_smul, smul_sub]
    module

theorem radialUnit_fderiv {z : E2} (hz : z ≠ 0) :
    fderiv ℝ radialUnit z = radialDerivative z := (radialUnit_hasFDerivAt hz).fderiv

theorem quarterTurn_radialUnit (z : E2) : quarterTurn (radialUnit z) = angularUnit z := by
  simp [radialUnit, angularUnit]

theorem quarterTurn_angularUnit (z : E2) : quarterTurn (angularUnit z) = -radialUnit z := by
  simp [radialUnit, angularUnit]

theorem coneAngularUnit_hasFDerivAt (nu : ℝ) {z : E2} (hz : z ≠ 0) :
    HasFDerivAt (coneAngularUnit nu) (nu • quarterTurn.comp (radialDerivative z)) z := by
  have h := (quarterTurn.hasFDerivAt.comp z (radialUnit_hasFDerivAt hz)).const_smul nu
  convert h using 1
  funext w
  simp [coneAngularUnit, quarterTurn_radialUnit]

theorem coneAngularUnit_contDiffAt (nu : ℝ) {z : E2} (hz : z ≠ 0) :
    ContDiffAt ℝ ∞ (coneAngularUnit nu) z := (angularUnit_contDiffAt hz).const_smul nu

/-- Genuine radial derivative of the radial frame vector vanishes. -/
theorem radialUnit_derivative_radial {z : E2} (hz : z ≠ 0) :
    fderiv ℝ radialUnit z (radialUnit z) = 0 := by
  rw [radialUnit_fderiv hz, radialDerivative_apply]
  simp [hz]

/-- The angular derivative of the radial vector is the actual polar 1/r term. -/
theorem radialUnit_derivative_angular (nu : ℝ) {z : E2} (hz : z ≠ 0) :
    fderiv ℝ radialUnit z (coneAngularUnit nu z) = ‖z‖⁻¹ • coneAngularUnit nu z := by
  rw [radialUnit_fderiv hz, radialDerivative_apply]
  simp

theorem coneAngularUnit_derivative_radial (nu : ℝ) {z : E2} (hz : z ≠ 0) :
    fderiv ℝ (coneAngularUnit nu) z (radialUnit z) = 0 := by
  rw [(coneAngularUnit_hasFDerivAt nu hz).fderiv]
  change nu • quarterTurn (radialDerivative z (radialUnit z)) = 0
  rw [← radialUnit_fderiv hz, radialUnit_derivative_radial hz, map_zero, smul_zero]

/-- This is the Euclidean derivative of the cone unit vector, not its cone connection. -/
theorem coneAngularUnit_derivative_angular (nu : ℝ) {z : E2} (hz : z ≠ 0) :
    fderiv ℝ (coneAngularUnit nu) z (coneAngularUnit nu z) =
      -(nu ^ 2 / ‖z‖) • radialUnit z := by
  rw [(coneAngularUnit_hasFDerivAt nu hz).fderiv]
  change nu • quarterTurn (radialDerivative z (coneAngularUnit nu z)) = _
  rw [← radialUnit_fderiv hz, radialUnit_derivative_angular nu hz]
  simp [coneAngularUnit, quarterTurn_angularUnit, smul_smul]
  module

/-- Actual Lie bracket [Er,Etheta], using genuine Cartesian field derivatives. -/
theorem radial_angular_bracket (nu : ℝ) {z : E2} (hz : z ≠ 0) :
    fderiv ℝ (coneAngularUnit nu) z (radialUnit z) -
      fderiv ℝ radialUnit z (coneAngularUnit nu z) =
        -‖z‖⁻¹ • coneAngularUnit nu z := by
  rw [coneAngularUnit_derivative_radial nu hz, radialUnit_derivative_angular nu hz]
  simp

end KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone
