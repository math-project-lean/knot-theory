import KnotHolonomy.Dots.Development.FlatCorrespondence.ParallelFrameTransitions

/-!
# The actual native gauge equation for two genuine parallel frames

The frame ratio is V U inverse, preserving the full group and the left-column
parallel equation. All derivatives are the existing native manifold derivatives.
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
  (A B : TangentMatrixForm 𝓘(ℝ, E) (M := M)) (U V : M → SU2) {x : M}

/-- Actual smooth matrix frame germs give an actual smooth full-group ratio germ. -/
theorem parallelFrameRatio_contMDiffAt
    (hU : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, Matrix2) ∞ (fun y => (U y : Matrix2)) x)
    (hV : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, Matrix2) ∞ (fun y => (V y : Matrix2)) x) :
    ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, Matrix2) ∞
      (fun y => ((V y * (U y)⁻¹ : SU2) : Matrix2)) x := by
  have hi : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, Matrix2) ∞
      (fun y => (((U y)⁻¹ : SU2) : Matrix2)) x :=
    matrix_conjTranspose_contDiff.contDiffAt.comp_contMDiffAt hU
  exact (matrix_contDiff_mul_coordinates contDiff_fst contDiff_snd).contDiffAt.comp_contMDiffAt
    (hV.prodMk_space hi)

/-- The full ratio of an A-parallel frame and a B-parallel frame obeys the
literal native gauge PDE dG = -B G + G A. -/
theorem parallelFrameRatio_mvfderiv
    (hU : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, Matrix2) (fun y => (U y : Matrix2)) x)
    (hV : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, Matrix2) (fun y => (V y : Matrix2)) x)
    (hUPDE : ∀ v : TangentSpace 𝓘(ℝ, E) x,
      mvfderiv 𝓘(ℝ, E) (fun y => (U y : Matrix2)) x v = -(A x v * (U x : Matrix2)))
    (hVPDE : ∀ v : TangentSpace 𝓘(ℝ, E) x,
      mvfderiv 𝓘(ℝ, E) (fun y => (V y : Matrix2)) x v = -(B x v * (V x : Matrix2)))
    (v : TangentSpace 𝓘(ℝ, E) x) :
    mvfderiv 𝓘(ℝ, E) (fun y => ((V y * (U y)⁻¹ : SU2) : Matrix2)) x v =
      -(B x v * ((V x * (U x)⁻¹ : SU2) : Matrix2)) +
        ((V x * (U x)⁻¹ : SU2) : Matrix2) * A x v := by
  have hi : (U x : Matrix2) * (((U x)⁻¹ : SU2) : Matrix2) = 1 := by
    change ((U x * (U x)⁻¹ : SU2) : Matrix2) = 1
    simp
  change mvfderiv 𝓘(ℝ, E)
    (fun y => (V y : Matrix2) * (((U y)⁻¹ : SU2) : Matrix2)) x v = _
  rw [matrix_mvfderiv_mul_apply 𝓘(ℝ, E) v hV
      (su2Inverse_mdifferentiableAt 𝓘(ℝ, E) U hU),
    su2Inverse_mvfderiv_apply 𝓘(ℝ, E) U v hU, hUPDE, hVPDE]
  simp only [Submonoid.coe_mul, mul_neg, neg_mul, neg_neg, mul_assoc, hi, mul_one]

/-- The derived native PDE gives precisely the existing canonical gauge action,
with its fixed sign convention. -/
theorem parallelFrameRatio_gaugeTransform
    (hU : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, Matrix2) (fun y => (U y : Matrix2)) x)
    (hV : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, Matrix2) (fun y => (V y : Matrix2)) x)
    (hUPDE : ∀ v : TangentSpace 𝓘(ℝ, E) x,
      mvfderiv 𝓘(ℝ, E) (fun y => (U y : Matrix2)) x v = -(A x v * (U x : Matrix2)))
    (hVPDE : ∀ v : TangentSpace 𝓘(ℝ, E) x,
      mvfderiv 𝓘(ℝ, E) (fun y => (V y : Matrix2)) x v = -(B x v * (V x : Matrix2)))
    (v : TangentSpace 𝓘(ℝ, E) x) :
    manifoldGaugeTransform 𝓘(ℝ, E) A (fun y => V y * (U y)⁻¹) x v = B x v := by
  have hi : ((V x * (U x)⁻¹ : SU2) : Matrix2) *
      (((V x * (U x)⁻¹)⁻¹ : SU2) : Matrix2) = 1 := by
    change (((V x * (U x)⁻¹) * (V x * (U x)⁻¹)⁻¹ : SU2) : Matrix2) = 1
    simp
  rw [manifoldGaugeTransform_apply, parallelFrameRatio_mvfderiv A B U V hU hV hUPDE hVPDE]
  simp only [add_mul, neg_mul, mul_assoc, hi, mul_one]
  abel

end KnotHolonomy.Dots.Development.FlatCorrespondence
