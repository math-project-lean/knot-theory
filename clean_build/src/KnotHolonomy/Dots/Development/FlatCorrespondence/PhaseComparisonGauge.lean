import KnotHolonomy.Dots.Development.FlatCorrespondence.PhaseAdjustedFrame
import KnotHolonomy.Dots.Development.FlatCorrespondence.BasedGaugeDifferential

/-! The actual relative full-SU2 comparison gauge, its initial identity,
exact deck invariance and genuine native connection transformation. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise
open Set Topology Manifold
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.Dots.Development.BoundaryTransport
namespace KnotHolonomy.Dots.Development.FlatCorrespondence
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology

variable {M : Type*} [TopologicalSpace M]

/-- The relative gauge compares the actual original frame with the explicitly
phase-adjusted initial frame, retaining the full group. -/
def phaseComparisonGauge (U0 U : M → SU2) (φ : M → ℝ) (x : M) : SU2 :=
  phaseAdjustedFrame U0 φ x * (U x)⁻¹

/-- Zero phase and the actual initial frame give the literal identity gauge. -/
theorem phaseComparisonGauge_initial (U0 U : M → SU2) (φ : M → ℝ) {x : M}
    (hφ : φ x = 0) (hU : U x = U0 x) : phaseComparisonGauge U0 U φ x = 1 := by
  rw [phaseComparisonGauge, phaseAdjustedFrame_of_zero U0 φ hφ, hU, mul_inv_cancel]

/-- The real PHASE DIFFERENCE adjusts the old full deck factor to the new
one, without choosing a zero initial longitude angle. -/
theorem phaseAdjustedFrame_deck (U0 : M → SU2) (φ : M → ℝ) (τ : M → M)
    (θ0 θ1 : ℝ) {x : M}
    (hU0 : U0 (τ x) = U0 x * Family.SU2Characters.meridian θ0)
    (hφ : φ (τ x) = φ x + θ1 - θ0) :
    phaseAdjustedFrame U0 φ (τ x) = phaseAdjustedFrame U0 φ x * Family.SU2Characters.meridian θ1 := by
  simp only [phaseAdjustedFrame]
  rw [hU0, hφ, mul_assoc, ← meridian_add]
  rw [show θ0 + (φ x + θ1 - θ0) = φ x + θ1 by ring, meridian_add, mul_assoc]

/-- Matching FULL SU2 deck factors cancel in the actual comparison gauge. -/
theorem phaseComparisonGauge_deck (U0 U : M → SU2) (φ : M → ℝ) (τ : M → M)
    (θ0 θ1 : ℝ) {x : M}
    (hU0 : U0 (τ x) = U0 x * Family.SU2Characters.meridian θ0)
    (hU : U (τ x) = U x * Family.SU2Characters.meridian θ1)
    (hφ : φ (τ x) = φ x + θ1 - θ0) :
    phaseComparisonGauge U0 U φ (τ x) = phaseComparisonGauge U0 U φ x := by
  rw [phaseComparisonGauge, phaseAdjustedFrame_deck U0 φ τ θ0 θ1 hU0 hφ, hU, phaseComparisonGauge]
  group

section Smooth
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H' : Type*} [TopologicalSpace H'] (I : ModelWithCorners ℝ E H') [ChartedSpace H' M]

/-- Actual matrix smoothness of the constructed comparison gauge. -/
theorem phaseComparisonGauge_contMDiff (U0 U : M → SU2) (φ : M → ℝ)
    (h0 : ContMDiff I 𝓘(ℝ, Matrix2) ∞ (fun x => (U0 x : Matrix2)))
    (hU : ContMDiff I 𝓘(ℝ, Matrix2) ∞ (fun x => (U x : Matrix2)))
    (hφ : ContMDiff I 𝓘(ℝ, ℝ) ∞ φ) :
    ContMDiff I 𝓘(ℝ, Matrix2) ∞ (fun x => (phaseComparisonGauge U0 U φ x : Matrix2)) :=
  matrix_contMDiff_mul I (phaseAdjustedFrame_contMDiff I U0 φ h0 hφ) (su2Inverse_contMDiff I U hU)
end Smooth

section NativeEquation
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ChartedSpace E M]

/-- The actual native gauge action sends the original form to the constructed
phase-adjusted baseline form, from the proved full parallel-frame equations. -/
theorem phaseComparisonGauge_transform
    (A0 A : TangentMatrixForm 𝓘(ℝ, E) (M := M)) (U0 U : M → SU2) (φ : M → ℝ) {x : M}
    (h0 : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, Matrix2) (fun y => (U0 y : Matrix2)) x)
    (hU : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, Matrix2) (fun y => (U y : Matrix2)) x)
    (hφ : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) φ x)
    (hH : (U0 x : Matrix2) * H = H * (U0 x : Matrix2))
    (h0PDE : ∀ v : TangentSpace 𝓘(ℝ, E) x,
      mvfderiv 𝓘(ℝ, E) (fun y => (U0 y : Matrix2)) x v = -(A0 x v * (U0 x : Matrix2)))
    (hUPDE : ∀ v : TangentSpace 𝓘(ℝ, E) x,
      mvfderiv 𝓘(ℝ, E) (fun y => (U y : Matrix2)) x v = -(A x v * (U x : Matrix2)))
    (v : TangentSpace 𝓘(ℝ, E) x) :
    manifoldGaugeTransform 𝓘(ℝ, E) A (phaseComparisonGauge U0 U φ) x v =
      phaseAdjustedForm 𝓘(ℝ, E) A0 φ x v := by
  have hR : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, Matrix2)
      (fun y => (Family.SU2Characters.meridian (φ y) : Matrix2)) x :=
    (meridianMatrix_contDiff.differentiable (by simp)).comp_mdifferentiableAt hφ
  exact parallelFrameRatio_gaugeTransform A (phaseAdjustedForm 𝓘(ℝ, E) A0 φ)
    U (phaseAdjustedFrame U0 φ) hU (matrix_mdifferentiableAt_mul 𝓘(ℝ, E) h0 hR) hUPDE
    (phaseAdjustedFrame_mvfderiv 𝓘(ℝ, E) A0 U0 φ h0 hφ hH h0PDE) v
end NativeEquation

end KnotHolonomy.Dots.Development.FlatCorrespondence
