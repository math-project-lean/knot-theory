import KnotHolonomy.ContractRevision20261109.SourceSmoothCollarGluing
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
The literal two piece inclusions of the existing collar quotient are
smooth, with smooth inverse on their open image. The manifold structure
is the SAME lifted-chart structure proved in SourceSmoothCollarGluing.
This supplies the coordinate compatibility needed for subsequent actual
geometric data gluing; no metric or orbifold-domain compatibility is assumed.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
open Set Function Manifold Filter Topology
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261109.SourceSmoothCollarInclusions
open SourceOpenCollarGluing SourceSmoothCollarGluing

variable {E H M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [Nonempty H] [TopologicalSpace M] [TopologicalSpace N]
  [ChartedSpace H M] [ChartedSpace H N]
  (I : ModelWithCorners ℝ E H) [IsManifold I ∞ M] [IsManifold I ∞ N]
  (e : OpenPartialHomeomorph M N) [IsManifold I ∞ (GluedCollar e)]

theorem leftChartAt_maximal (x : M) :
    leftChart e (chartAt H x) ∈ IsManifold.maximalAtlas I ∞ (GluedCollar e) :=
  IsManifold.subset_maximalAtlas ⟨Sum.inl x, rfl⟩

theorem rightChartAt_maximal (y : N) :
    rightChart e (chartAt H y) ∈ IsManifold.maximalAtlas I ∞ (GluedCollar e) :=
  IsManifold.subset_maximalAtlas ⟨Sum.inr y, rfl⟩

theorem leftInclusion_smooth : ContMDiff I I ∞ (leftInclusion e) := by
  intro x
  let c := chartAt H x
  have hx : x ∈ c.source := mem_chart_source H x
  have ht : c x ∈ (leftChart e c).target := c.map_source hx
  have hs := ((contMDiffOn_symm_of_mem_maximalAtlas (leftChartAt_maximal I e x)).contMDiffAt
    ((leftChart e c).open_target.mem_nhds ht)).comp x
    ((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (I := I) x)).contMDiffAt
      (c.open_source.mem_nhds hx))
  apply hs.congr_of_eventuallyEq
  filter_upwards [c.open_source.mem_nhds hx] with y hy
  change leftInclusion e y = leftInclusion e (c.symm (c y))
  rw [c.left_inv hy]

theorem rightInclusion_smooth : ContMDiff I I ∞ (rightInclusion e) := by
  intro y
  let c := chartAt H y
  have hy : y ∈ c.source := mem_chart_source H y
  have ht : c y ∈ (rightChart e c).target := c.map_source hy
  have hs := ((contMDiffOn_symm_of_mem_maximalAtlas (rightChartAt_maximal I e y)).contMDiffAt
    ((rightChart e c).open_target.mem_nhds ht)).comp y
    ((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (I := I) y)).contMDiffAt
      (c.open_source.mem_nhds hy))
  apply hs.congr_of_eventuallyEq
  filter_upwards [c.open_source.mem_nhds hy] with z hz
  change rightInclusion e z = rightInclusion e (c.symm (c z))
  rw [c.left_inv hz]

def leftOpenChart [Nonempty M] : OpenPartialHomeomorph M (GluedCollar e) :=
  (leftInclusion_isOpenEmbedding e).toOpenPartialHomeomorph (leftInclusion e)

def rightOpenChart [Nonempty N] : OpenPartialHomeomorph N (GluedCollar e) :=
  (rightInclusion_isOpenEmbedding e).toOpenPartialHomeomorph (rightInclusion e)

theorem leftOpenChart_inverse_smoothOn [Nonempty M] :
    ContMDiffOn I I ∞ (leftOpenChart e).symm (leftOpenChart e).target := by
  intro q hq
  rw [leftOpenChart, IsOpenEmbedding.toOpenPartialHomeomorph_target] at hq
  obtain ⟨x, rfl⟩ := hq
  let c := chartAt H x
  have hx : x ∈ c.source := mem_chart_source H x
  have hlx : leftInclusion e x ∈ (leftChart e c).source := ⟨x, hx, rfl⟩
  have ht : leftChart e c (leftInclusion e x) ∈ c.target := by
    rw [leftChart, OpenPartialHomeomorph.lift_openEmbedding_apply]
    exact c.map_source hx
  have hs := ((contMDiffOn_symm_of_mem_maximalAtlas
    (IsManifold.chart_mem_maximalAtlas (I := I) x)).contMDiffAt
      (c.open_target.mem_nhds ht)).comp (leftInclusion e x)
    ((contMDiffOn_of_mem_maximalAtlas (leftChartAt_maximal I e x)).contMDiffAt
      ((leftChart e c).open_source.mem_nhds hlx))
  apply ContMDiffAt.contMDiffWithinAt
  apply hs.congr_of_eventuallyEq
  filter_upwards [(leftChart e c).open_source.mem_nhds hlx] with z hz
  obtain ⟨y, hy, rfl⟩ := hz
  change (leftOpenChart e).symm (leftInclusion e y) = c.symm (leftChart e c (leftInclusion e y))
  rw [leftChart, OpenPartialHomeomorph.lift_openEmbedding_apply, c.left_inv hy]
  exact (leftOpenChart e).left_inv (mem_univ y)

theorem rightOpenChart_inverse_smoothOn [Nonempty N] :
    ContMDiffOn I I ∞ (rightOpenChart e).symm (rightOpenChart e).target := by
  intro q hq
  rw [rightOpenChart, IsOpenEmbedding.toOpenPartialHomeomorph_target] at hq
  obtain ⟨y, rfl⟩ := hq
  let c := chartAt H y
  have hy : y ∈ c.source := mem_chart_source H y
  have hly : rightInclusion e y ∈ (rightChart e c).source := ⟨y, hy, rfl⟩
  have ht : rightChart e c (rightInclusion e y) ∈ c.target := by
    rw [rightChart, OpenPartialHomeomorph.lift_openEmbedding_apply]
    exact c.map_source hy
  have hs := ((contMDiffOn_symm_of_mem_maximalAtlas
    (IsManifold.chart_mem_maximalAtlas (I := I) y)).contMDiffAt
      (c.open_target.mem_nhds ht)).comp (rightInclusion e y)
    ((contMDiffOn_of_mem_maximalAtlas (rightChartAt_maximal I e y)).contMDiffAt
      ((rightChart e c).open_source.mem_nhds hly))
  apply ContMDiffAt.contMDiffWithinAt
  apply hs.congr_of_eventuallyEq
  filter_upwards [(rightChart e c).open_source.mem_nhds hly] with z hz
  obtain ⟨v, hv, rfl⟩ := hz
  change (rightOpenChart e).symm (rightInclusion e v) = c.symm (rightChart e c (rightInclusion e v))
  rw [rightChart, OpenPartialHomeomorph.lift_openEmbedding_apply, c.left_inv hv]
  exact (rightOpenChart e).left_inv (mem_univ v)

def leftInclusionPartialDiffeomorph [Nonempty M] :
    PartialDiffeomorph I I M (GluedCollar e) ∞ where
  toPartialEquiv := (leftOpenChart e).toPartialEquiv
  open_source := (leftOpenChart e).open_source
  open_target := (leftOpenChart e).open_target
  contMDiffOn_toFun := (leftInclusion_smooth I e).contMDiffOn
  contMDiffOn_invFun := leftOpenChart_inverse_smoothOn I e

def rightInclusionPartialDiffeomorph [Nonempty N] :
    PartialDiffeomorph I I N (GluedCollar e) ∞ where
  toPartialEquiv := (rightOpenChart e).toPartialEquiv
  open_source := (rightOpenChart e).open_source
  open_target := (rightOpenChart e).open_target
  contMDiffOn_toFun := (rightInclusion_smooth I e).contMDiffOn
  contMDiffOn_invFun := rightOpenChart_inverse_smoothOn I e

#print axioms leftInclusionPartialDiffeomorph
#print axioms rightInclusionPartialDiffeomorph
end KnotHolonomy.ContractRevision20261109.SourceSmoothCollarInclusions
