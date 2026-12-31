import KnotHolonomy.Dots.Development.SingularAnalysis.NormalConeFrameCalculus
import KnotHolonomy.Dots.Development.SingularAnalysis.SU2SingularModel

/-!
# Native exterior differentiation of actual Hilbert-su2 normal one-forms

The 1/r correction comes from differentiating the genuine polar frame. Every
identity involving a section derivative requires actual differentiability.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
open scoped InnerProductSpace ContDiff

namespace KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone
open KnotHolonomy.Dots.SharedGeometry
open SU2HilbertTrace SU2SingularModel

/-- Actual normal Hilbert-su2-valued covector. -/
abbrev ColorCovector := E2 →L[ℝ] HilbertSU2

/-- Actual coefficient in the proved unit radial frame. -/
def radialCoefficient (a : E2 → ColorCovector) (z : E2) : HilbertSU2 := a z (radialUnit z)

/-- Actual coefficient in the proved unit cone-angular frame. -/
def angularCoefficient (nu : ℝ) (a : E2 → ColorCovector) (z : E2) : HilbertSU2 :=
  a z (coneAngularUnit nu z)

/-- Native Cartesian exterior derivative before changing frame. -/
def nativeExterior (a : E2 → ColorCovector) (z u v : E2) : HilbertSU2 :=
  fderiv ℝ a z u v - fderiv ℝ a z v u

theorem radialCoefficient_differentiableAt {a : E2 → ColorCovector} {z : E2}
    (ha : DifferentiableAt ℝ a z) (hz : z ≠ 0) :
    DifferentiableAt ℝ (radialCoefficient a) z :=
  ha.clm_apply (radialUnit_hasFDerivAt hz).differentiableAt

theorem angularCoefficient_differentiableAt (nu : ℝ) {a : E2 → ColorCovector} {z : E2}
    (ha : DifferentiableAt ℝ a z) (hz : z ≠ 0) :
    DifferentiableAt ℝ (angularCoefficient nu a) z :=
  ha.clm_apply (coneAngularUnit_hasFDerivAt nu hz).differentiableAt

/-- The actual normal exterior derivative contains +a_theta/r. -/
theorem nativeExterior_frame (nu : ℝ) {a : E2 → ColorCovector} {z : E2}
    (ha : DifferentiableAt ℝ a z) (hz : z ≠ 0) :
    nativeExterior a z (radialUnit z) (coneAngularUnit nu z) =
      fderiv ℝ (angularCoefficient nu a) z (radialUnit z) -
      fderiv ℝ (radialCoefficient a) z (coneAngularUnit nu z) +
      ‖z‖⁻¹ • angularCoefficient nu a z := by
  change nativeExterior a z (radialUnit z) (coneAngularUnit nu z) =
    fderiv ℝ (fun w => a w (coneAngularUnit nu w)) z (radialUnit z) -
    fderiv ℝ (fun w => a w (radialUnit w)) z (coneAngularUnit nu z) +
    ‖z‖⁻¹ • a z (coneAngularUnit nu z)
  rw [fderiv_clm_apply ha (coneAngularUnit_hasFDerivAt nu hz).differentiableAt,
    fderiv_clm_apply ha (radialUnit_hasFDerivAt hz).differentiableAt]
  simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    coneAngularUnit_derivative_radial nu hz, radialUnit_derivative_angular nu hz,
    map_zero, zero_add, map_smul]
  unfold nativeExterior
  abel

/-- The original uncut -omega H dtheta, now on the actual normal E2. -/
def referenceNormal (omega : ℝ) (z : E2) : ColorCovector :=
  (thetaForm z).smulRight (-omega • hilbertGenerator)

theorem referenceNormal_matrix (omega : ℝ) (z u : E2) :
    toMatrix (referenceNormal omega z u) =
      ((ReferenceConnection.normalComplexCLM z)⁻¹ * ReferenceConnection.normalComplexCLM u).im •
        (-omega • KnotHolonomy.Analysis.SU2AngularConnection.H) := by
  change toMatrix (thetaForm z u • (-omega • hilbertGenerator)) = _
  rw [map_smul, map_smul, hilbertGenerator_matrix]
  rfl

theorem referenceNormal_radial (omega : ℝ) {z : E2} (hz : z ≠ 0) :
    referenceNormal omega z (radialUnit z) = 0 := by
  simp [referenceNormal, thetaForm_eq hz]

theorem referenceNormal_angular (omega nu : ℝ) {z : E2} (hz : z ≠ 0) :
    referenceNormal omega z (coneAngularUnit nu z) =
      -(nu * omega / ‖z‖) • hilbertGenerator := by
  simp [referenceNormal, thetaForm_eq hz, coneAngularUnit, hz, smul_smul]
  congr 1
  ring

/-- Native coupled exterior derivative with the original actual adjoint bracket. -/
def coupledExterior (omega : ℝ) (a : E2 → ColorCovector) (z u v : E2) : HilbertSU2 :=
  nativeExterior a z u v +
    SU2HolderBracket.bracket (referenceNormal omega z u) (a z v) -
    SU2HolderBracket.bracket (referenceNormal omega z v) (a z u)

/-- Actual unit-angular covariant derivative of a coefficient section. -/
def angularCovariant (omega nu : ℝ) (f : E2 → HilbertSU2) (z : E2) : HilbertSU2 :=
  fderiv ℝ f z (coneAngularUnit nu z) +
    SU2HolderBracket.bracket (referenceNormal omega z (coneAngularUnit nu z)) (f z)

/-- The genuine coupled normal exterior row, including its polar frame correction. -/
theorem coupledExterior_frame (omega nu : ℝ) {a : E2 → ColorCovector} {z : E2}
    (ha : DifferentiableAt ℝ a z) (hz : z ≠ 0) :
    coupledExterior omega a z (radialUnit z) (coneAngularUnit nu z) =
      fderiv ℝ (angularCoefficient nu a) z (radialUnit z) -
      angularCovariant omega nu (radialCoefficient a) z +
      ‖z‖⁻¹ • angularCoefficient nu a z := by
  rw [coupledExterior, nativeExterior_frame nu ha hz, referenceNormal_radial omega hz]
  simp only [map_zero, zero_apply, add_zero]
  unfold angularCovariant radialCoefficient
  abel

end KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone
