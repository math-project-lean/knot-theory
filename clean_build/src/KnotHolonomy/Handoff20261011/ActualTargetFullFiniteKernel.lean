import KnotHolonomy.Handoff20261011.ActualTargetFullCompactness
import KnotHolonomy.Handoff20261011.NativeGraphFiniteKernel

/-!
# Finite kernel for the full actual family and the same actual baseline

These consumers use the already proved compact graph inclusions. They take
neither finite dimensionality nor compactness as an input, and keep the same
actual target data, full beta, cone, native L2 space and minimal operators.
They do not assert a dimension, Hodge identification or uniform spectral gap.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000
open Set Function Filter Topology Manifold MeasureTheory Bundle
open scoped Manifold ContDiff InnerProductSpace Matrix Matrix.Norms.Elementwise

namespace KnotHolonomy.Handoff20261011.ActualTargetBirthInputs
open TargetConvention
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Dots.Development
open SphereIntegration GaugeGeometry ManifoldConnections ReferenceConnection
open SingularAnalysis SingularAnalysis.FixedCone SU2HilbertTrace SU2OneForm
open FixedConeBridge KnotHolonomy.Analysis.SU2AngularConnection
open NativeGraphFiniteKernel

/-- Each member of the actual full family has finite-dimensional kernel in
the unchanged original partial-map domain. -/
theorem targetFullMinimal_kernel_finiteDimensional (m : ℕ) (hm : 2 ≤ m) (z₀ : Circle)
    (lambda : birthTargetResidueInterval m) :
    FiniteDimensional ℝ (targetFullMinimalHessian m hm z₀ lambda).toFun.ker := by
  exact nativeMinimal_kernel_finiteDimensional (targetRepresentative m)
    (targetConeIndex_pos m hm) z₀ (targetFullResidueForm m hm lambda)
    (targetFullResidueForm_mem_su2 m hm lambda)
    (targetFullResidueForm_contMDiff m hm lambda)
    (targetFullGraphValue_isCompact m hm z₀ lambda)

/-- The same actual P.toBaseline has finite-dimensional original native
minimal kernel on the same cone and L2 carrier. -/
theorem targetBaselineMinimal_kernel_finiteDimensional (m : ℕ) (hm : 2 ≤ m) (z₀ : Circle) :
    FiniteDimensional ℝ (minimalHessian (targetRepresentative m)
      (targetConeIndex_pos m hm) z₀ (targetBaseline m hm).form
      (targetBaseline m hm).mem_su2 (targetBaseline m hm).smooth).toFun.ker := by
  exact nativeMinimal_kernel_finiteDimensional (targetRepresentative m)
    (targetConeIndex_pos m hm) z₀ (targetBaseline m hm).form
    (targetBaseline m hm).mem_su2 (targetBaseline m hm).smooth
    (targetBaselineGraphValue_isCompact m hm z₀)

end KnotHolonomy.Handoff20261011.ActualTargetBirthInputs
