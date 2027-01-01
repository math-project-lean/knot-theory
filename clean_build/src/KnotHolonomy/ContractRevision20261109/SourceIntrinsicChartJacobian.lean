import KnotHolonomy.ContractRevision20261109.SourceChartDensityTransition
import Mathlib.LinearAlgebra.Determinant

/-! The finite-basis determinant in the actual density law is exactly the
intrinsic determinant of the SAME continuous derivative, as required by
the within-set change-of-variables theorem. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold Filter Topology Bundle
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261109.SourceIntrinsicChartJacobian
open SourceChartMetricDensity SourceMetricDensityPullback SourceChartDensityTransition

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem metricBasisMatrix_det (b : Module.Basis ι ℝ E) (L : E →L[ℝ] E) :
    (metricBasisMatrix b L).det=LinearMap.det L.toLinearMap := by
  have hm : metricBasisMatrix b L=LinearMap.toMatrix b b L.toLinearMap := by
    ext i j
    simp [metricBasisMatrix,LinearMap.toMatrix_apply]
  rw [hm]
  exact LinearMap.det_toMatrix b L.toLinearMap

variable {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

def modelCoordinateDerivative (f : H → H) (z : H) : E →L[ℝ] E :=
  (tangentSpaceCastModel I (f z)).toContinuousLinearMap.comp
    ((mfderiv I I f z).comp (tangentSpaceCastModel I z).symm.toContinuousLinearMap)

theorem modelCoordinateDerivative_apply (f : H → H) (z : H) (v : E) :
    modelCoordinateDerivative I f z v=mfderiv I I f z v := rfl

theorem chartMetricDensity_intrinsic_transition (b : Module.Basis ι ℝ E)
    (g : ∀ z : M,TangentSpace I z →L[ℝ] TangentSpace I z →L[ℝ] ℝ)
    (p q : M) (z : H) (hp : z∈(chartAt H p).target)
    (hq : (chartAt H p).symm z∈(chartAt H q).source) :
    chartMetricDensity I b g p z=
      |LinearMap.det (modelCoordinateDerivative I (metricChartTransition p q) z).toLinearMap| *
        chartMetricDensity I b g q (metricChartTransition p q z) := by
  calc
    chartMetricDensity I b g p z=
      |(metricBasisMatrix b (mfderiv I I (metricChartTransition p q) z)).det| *
        chartMetricDensity I b g q (metricChartTransition p q z) :=
      chartMetricDensity_transition I b g p q z hp hq
    _=|(metricBasisMatrix b (modelCoordinateDerivative I (metricChartTransition p q) z)).det| *
        chartMetricDensity I b g q (metricChartTransition p q z) := rfl
    _=_ := congrArg (fun r : ℝ => |r| * chartMetricDensity I b g q (metricChartTransition p q z))
      (metricBasisMatrix_det b (modelCoordinateDerivative I (metricChartTransition p q) z))

#print axioms chartMetricDensity_intrinsic_transition
end KnotHolonomy.ContractRevision20261109.SourceIntrinsicChartJacobian
