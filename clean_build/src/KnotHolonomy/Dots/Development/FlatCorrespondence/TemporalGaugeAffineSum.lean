import KnotHolonomy.Dots.Development.GaugeGeometry.ManifoldGauge

/-! Actual affine gluing law for the existing native gauge action. The
partition sum-one relation accounts for the inhomogeneous derivative term. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise
open Manifold
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.Dots.Development.GaugeGeometry
namespace KnotHolonomy.Dots.Development.FlatCorrespondence

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- Native gauge action preserves actual finite affine combinations of forms;
the weights are real constants on the manifold being differentiated. -/
theorem manifoldGaugeTransform_affine_sum {ι : Type*} (s : Finset ι) (c : ι → ℝ)
    (hc : ∑ k ∈ s, c k = 1) (A : ι → TangentMatrixForm I (M := M)) (g : M → SU2) :
    manifoldGaugeTransform I (∑ k ∈ s, c k • A k) g =
      ∑ k ∈ s, c k • manifoldGaugeTransform I (A k) g := by
  funext x
  apply ContinuousLinearMap.ext
  intro u
  simp only [manifoldGaugeTransform_apply, Finset.sum_apply, Pi.smul_apply,
    ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply]
  simp_rw [Finset.mul_sum, Finset.sum_mul, Algebra.mul_smul_comm, Algebra.smul_mul_assoc,
    smul_sub]
  rw [Finset.sum_sub_distrib, ← Finset.sum_smul, hc, one_smul]

end KnotHolonomy.Dots.Development.FlatCorrespondence
