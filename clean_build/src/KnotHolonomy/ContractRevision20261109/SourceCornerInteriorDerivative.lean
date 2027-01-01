import KnotHolonomy.ContractRevision20261109.SourceCornerChartMeasure
import KnotHolonomy.ContractRevision20261109.SourceInteriorEuclideanCharts

/-! The genuine Euclidean derivative of a full-corner chart inverse at
an actual interior coordinate is its original manifold derivative.
No derivative across the boundary or axis projection is introduced. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology Manifold Bundle
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261109.SourceCornerInteriorDerivative
open SourceCornerChartMeasure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [MeasurableSpace E] [BorelSpace E]
variable {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [MeasurableSpace M] [BorelSpace M]

theorem cornerChartPoint_interior_target (p : M) (w : E)
    (hw : w∈cornerChartTarget I p) : I.symm w∈(chartAt H p).target := by
  obtain ⟨z,hz,rfl⟩ := hw
  simpa only [ModelWithCorners.left_inv] using hz

theorem cornerChartPoint_interior_derivative (p : M) (w : E)
    (hw : w∈cornerChartTarget I p) (hi : w∈interior (range I)) :
    mfderiv 𝓘(ℝ,E) I (cornerChartPoint I p) w=
      mfderiv I I (chartAt H p).symm (I.symm w) := by
  have hz := cornerChartPoint_interior_target I p w hw
  have hf := (contMDiffOn_chart_symm (I := I) (x := p) (n := ∞)).contMDiffAt
    ((chartAt H p).open_target.mem_nhds hz)
  have hI := (I.hasMFDerivWithinAt_symm (interior_subset hi)).hasMFDerivAt
    (mem_interior_iff_mem_nhds.mp hi)
  change mfderiv 𝓘(ℝ,E) I ((chartAt H p).symm ∘ I.symm) w=_
  rw [mfderiv_comp w (hf.mdifferentiableAt (by simp)) hI.mdifferentiableAt,hI.mfderiv]
  exact ContinuousLinearMap.comp_id _

#print axioms cornerChartPoint_interior_derivative
end KnotHolonomy.ContractRevision20261109.SourceCornerInteriorDerivative
