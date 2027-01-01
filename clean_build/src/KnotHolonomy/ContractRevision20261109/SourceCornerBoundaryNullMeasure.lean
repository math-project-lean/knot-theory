import KnotHolonomy.ContractRevision20261109.SourceCornerChartNullMeasure
import KnotHolonomy.ContractRevision20261109.SourceInteriorEuclideanCharts
import KnotHolonomy.ContractRevision20261020.NativeNormalCoverAlmostEverywhere

/-! The actual intrinsic boundary is null for the SAME full-corner
metric-density measure. No boundaryless instance is put on the cap. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology Manifold Bundle MeasureTheory
open scoped Topology Manifold ContDiff ENNReal
namespace KnotHolonomy.ContractRevision20261109.SourceCornerBoundaryNullMeasure
open SourceCornerChartMeasure SourceCornerChartNullMeasure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [MeasurableSpace E] [BorelSpace E]
variable {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [MeasurableSpace M] [BorelSpace M]

 theorem cornerChartPoint_boundary_mem_frontier (p : M) (w : E)
    (hw : w∈cornerChartTarget I p)
    (hB : I.IsBoundaryPoint (cornerChartPoint I p w)) : w∈frontier (range I) := by
  obtain ⟨z,hz,rfl⟩ := hw
  have hp : cornerChartPoint I p (I z)=(chartAt H p).symm z := by
    simp only [cornerChartPoint,ModelWithCorners.left_inv]
  rw [hp] at hB
  have hsrc := (chartAt H p).map_target hz
  have hcoord : (chartAt H p).extend I ((chartAt H p).symm z)=I z := by
    change I ((chartAt H p) ((chartAt H p).symm z))=I z
    rw [(chartAt H p).right_inv hz]
  change I z∈closure (range I) ∧ I z∉interior (range I)
  refine ⟨subset_closure (mem_range_self z),?_⟩
  intro hi
  have he : (chartAt H p).extend I ((chartAt H p).symm z)∈
      interior ((chartAt H p).extend I).target := by
    rw [hcoord]
    exact (chartAt H p).mem_interior_extend_target hz hi
  have hinter : I.IsInteriorPoint ((chartAt H p).symm z) :=
    (I.isInteriorPoint_iff_of_mem_atlas (n := ∞) (by simp) (chart_mem_atlas H p) hsrc).mpr he
  exact ((I.isInteriorPoint_iff_not_isBoundaryPoint _).mp hinter) hB

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable [FiniteDimensional ℝ E] [T2Space M] [CompactSpace M]

theorem measure_intrinsic_boundary_zero (μ : Measure E) (b : Module.Basis ι ℝ E)
    (g : ∀ z : M,TangentSpace I z →L[ℝ] TangentSpace I z →L[ℝ] ℝ)
    (σ : Measure M)
    (hσ : ∀ p,σ.restrict (chartAt H p).source=cornerChartMeasure I μ b g p)
    (hboundary : μ (frontier (range I))=0) : σ (I.boundary M)=0 := by
  have hB := (I.isClosed_boundary (M := M) (n := ∞) (by simp)).measurableSet
  apply measure_zero_of_all_chart_zero I σ _ hB
  intro p
  rw [hσ p]
  apply cornerChartMeasure_zero_of_null_set I μ b g p _ hB _ hboundary
  exact cornerChartPoint_boundary_mem_frontier I p

#print axioms cornerChartPoint_boundary_mem_frontier
#print axioms measure_intrinsic_boundary_zero
end KnotHolonomy.ContractRevision20261109.SourceCornerBoundaryNullMeasure
