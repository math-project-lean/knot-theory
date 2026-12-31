import KnotHolonomy.Dots.Development.SingularAnalysis.SingularEuclideanReference
import KnotHolonomy.Dots.Development.ReferenceConnection.LogarithmicExactness
import KnotHolonomy.Dots.Development.GaugeGeometry.AdjointDerivative

/-!
# Local exactness and genuine flatness of the singular E4 reference

The singular coefficient is compared with a rotated-log potential on an actual
neighborhood of each point off the codimension-two axis. Its existing matrix
curvature vanishes there. No conclusion is asserted across the removed axis.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
open scoped Matrix Matrix.Norms.Elementwise ContDiff
open Filter Set Topology

namespace KnotHolonomy.Dots.Development.SingularAnalysis.SingularReference
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.ReferenceConnection
open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.Analysis.SU2AngularConnection

attribute [local instance] LieRing.ofAssociativeRing

/-- The literal singular form agrees with an exact scalar differential as a germ. -/
theorem referenceForm_eventually_exact (omega : ℝ) {p : E4} (hp : p ∈ punctured) :
    referenceForm omega =ᶠ[𝓝 p]
      (fun q => (fderiv ℝ (rotatedArgument (normalCoordinate p) ∘ normalCoordinate) q).smulRight
        (-omega • H)) := by
  have hs : (normalCoordinate p)⁻¹ * normalCoordinate p ∈ Complex.slitPlane := by
    simpa only [inv_mul_cancel₀ hp] using Complex.one_mem_slitPlane
  have hslit := (continuousAt_const.mul normalCoordinate.continuous.continuousAt).preimage_mem_nhds
    (Complex.isOpen_slitPlane.mem_nhds hs)
  filter_upwards [hslit] with q hq
  rw [rotatedArgument_comp_fderiv normalCoordinate (normalCoordinate p) hp
    normalCoordinate.differentiableAt hq, normalCoordinate.fderiv]
  rfl

/-- Genuine smoothness of the chosen local potential at its nonzero center. -/
theorem reference_potential_contDiffAt {p : E4} (hp : p ∈ punctured) :
    ContDiffAt ℝ ∞ (rotatedArgument (normalCoordinate p) ∘ normalCoordinate) p :=
  (rotatedArgument_contDiffAt_center _ hp).comp p normalCoordinate.contDiff.contDiffAt

/-- The actual uncut reference has genuinely smooth coefficients off the axis. -/
theorem referenceForm_contDiffAt (omega : ℝ) {p : E4} (hp : p ∈ punctured) :
    ContDiffAt ℝ ∞ (referenceForm omega) p := by
  have hd : ContDiffAt ℝ ∞
      (fderiv ℝ (rotatedArgument (normalCoordinate p) ∘ normalCoordinate)) p :=
    (reference_potential_contDiffAt hp).fderiv_right (by simp)
  exact (hd.smulRight contDiffAt_const).congr_of_eventuallyEq
    (referenceForm_eventually_exact omega hp)

theorem referenceForm_contDiffOn (omega : ℝ) : ContDiffOn ℝ ∞ (referenceForm omega) punctured :=
  fun _ hp => (referenceForm_contDiffAt omega hp).contDiffWithinAt

/-- Flatness uses the existing genuine matrix curvature and its calculus laws. -/
theorem referenceForm_curvature_zero (omega : ℝ) {p : E4} (hp : p ∈ punctured) (u v : E4) :
    matrixFormCurvature (referenceForm omega) p u v = 0 := by
  rw [matrixFormCurvature_congr_of_eventuallyEq (referenceForm_eventually_exact omega hp) u v]
  exact matrixFormCurvature_exact_scalar _ _ p u v
    ((reference_potential_contDiffAt hp).of_le (by simp))

/-- Exact native angular covariant derivative on an actual matrix-valued section. -/
theorem reference_native_angular (omega : ℝ) {p : E4} (hp : p ∈ punctured)
    (a : E4 → Matrix2) :
    adjointCovariantDerivative (referenceForm omega) a p (angularVector p) =
      KnotHolonomy.Analysis.SU2BoundaryAngular.boundaryMeridianDerivative omega
        (a p) (fderiv ℝ a p (angularVector p)) := by
  exact reference_adjoint_angular omega hp (a p) (fderiv ℝ a p (angularVector p))

/-- The unit-angular covariant expression has the actual r⁻¹ factor. -/
theorem reference_native_angularUnit (omega : ℝ) {p : E4} (hp : p ∈ punctured)
    (a : E4 → Matrix2) :
    adjointCovariantDerivative (referenceForm omega) a p (angularUnit p) =
      (radius p)⁻¹ • KnotHolonomy.Analysis.SU2BoundaryAngular.boundaryMeridianDerivative omega
        (a p) (fderiv ℝ a p (angularVector p)) := by
  rw [← reference_native_angular omega hp, angularUnit, adjointCovariantDerivative,
    adjointCovariantDerivative, map_smul, map_smul, Algebra.smul_mul_assoc,
    Algebra.mul_smul_comm, smul_add, smul_sub]

end KnotHolonomy.Dots.Development.SingularAnalysis.SingularReference
