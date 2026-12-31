import KnotHolonomy.Dots.Development.FlatCorrespondence.ParallelFrameTransitions

/-!
# Genuine gauge changes of full parallel frames

The native product rule and the fixed gauge convention prove the transformed
parallel equation. Two actual flat frame atlases then have locally constant
full-SU2 gauge coefficients, ready for an actual covering-space map.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise
open Set Topology Filter Manifold Bundle
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.BoundaryTransport
open KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.Dots.Development.GaugeGeometry
namespace KnotHolonomy.Dots.Development.FlatCorrespondence
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]

/-- An actual differentiable gauge carries a genuine parallel matrix frame to
a parallel matrix frame of the actual transformed tangent form. -/
theorem gaugeAppliedFrame_mvfderiv
    (A : TangentMatrixForm 𝓘(ℝ, E) (M := M)) (g U : M → SU2) {x : M}
    (hg : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, Matrix2) (fun y => (g y : Matrix2)) x)
    (hU : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, Matrix2) (fun y => (U y : Matrix2)) x)
    (hUPDE : ∀ v : TangentSpace 𝓘(ℝ, E) x,
      mvfderiv 𝓘(ℝ, E) (fun y => (U y : Matrix2)) x v = -(A x v * (U x : Matrix2)))
    (v : TangentSpace 𝓘(ℝ, E) x) :
    mvfderiv 𝓘(ℝ, E) (fun y => ((g y * U y : SU2) : Matrix2)) x v =
      -(manifoldGaugeTransform 𝓘(ℝ, E) A g x v * ((g x * U x : SU2) : Matrix2)) := by
  have hi : (((g x)⁻¹ : SU2) : Matrix2) * (g x : Matrix2) = 1 := by
    change (((g x)⁻¹ * g x : SU2) : Matrix2) = 1
    simp
  change mvfderiv 𝓘(ℝ, E) (fun y => (g y : Matrix2) * (U y : Matrix2)) x v = _
  rw [matrix_mvfderiv_mul_apply 𝓘(ℝ, E) v hg hU, hUPDE, manifoldGaugeTransform_apply]
  simp only [Submonoid.coe_mul, mul_neg, sub_mul, neg_sub, mul_assoc,
    ← mul_assoc (((g x)⁻¹ : SU2) : Matrix2) (g x : Matrix2), hi, one_mul]
  abel

/-- Actual source-to-target full frame coefficient of a supplied genuine gauge. -/
def parallelFrameGaugeCoefficient (g U V : M → SU2) (x : M) : SU2 :=
  parallelFrameChange (fun y => g y * U y) V x

/-- The full coefficient is locally constant on every actual open common frame
domain, as a consequence of the genuine gauge and parallel equations. -/
theorem parallelFrameGaugeCoefficient_locallyConstant [IsManifold 𝓘(ℝ, E) ∞ M]
    (A B : TangentMatrixForm 𝓘(ℝ, E) (M := M)) (g U V : M → SU2)
    {S : Set M} (hS : IsOpen S)
    (hg : ∀ x ∈ S, MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, Matrix2) (fun y => (g y : Matrix2)) x)
    (hU : ∀ x ∈ S, MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, Matrix2) (fun y => (U y : Matrix2)) x)
    (hV : ∀ x ∈ S, MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, Matrix2) (fun y => (V y : Matrix2)) x)
    (hUPDE : ∀ x ∈ S, ∀ v : TangentSpace 𝓘(ℝ, E) x,
      mvfderiv 𝓘(ℝ, E) (fun y => (U y : Matrix2)) x v = -(A x v * (U x : Matrix2)))
    (hVPDE : ∀ x ∈ S, ∀ v : TangentSpace 𝓘(ℝ, E) x,
      mvfderiv 𝓘(ℝ, E) (fun y => (V y : Matrix2)) x v = -(B x v * (V x : Matrix2)))
    (hAB : ∀ x ∈ S, manifoldGaugeTransform 𝓘(ℝ, E) A g x = B x) :
    IsLocallyConstant (fun x : S => parallelFrameGaugeCoefficient g U V x.val) := by
  apply parallelFrameChange_locallyConstant B (fun y => g y * U y) V hS
  · intro x hx
    exact matrix_mdifferentiableAt_mul 𝓘(ℝ, E) (hg x hx) (hU x hx)
  · exact hV
  · intro x hx v
    rw [gaugeAppliedFrame_mvfderiv A g U (hg x hx) (hU x hx) (hUPDE x hx), hAB x hx]
  · exact hVPDE

end KnotHolonomy.Dots.Development.FlatCorrespondence
