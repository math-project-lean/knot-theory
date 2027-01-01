import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC07NativeChartRegularity
noncomputable section
set_option autoImplicit false
open Set Filter Bundle Manifold Matrix
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.DG02
open GC02 GC03 GC04 GC07
variable {m : ℕ} {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [TopologicalSpace M] [ChartedSpace H M]
local notation "V" => Coord m
local notation "Iv" => 𝓘(ℝ,V)
variable [IsManifold I ∞ M] [FiniteDimensional ℝ E] [CompactSpace M] [T2Space M]
theorem intrinsic_spray_overlap (G : FibreTensor (M := M) I) (hg : ChartSmoothTensorOn I G univ)
    (sym : ∀ q u v, G q u v = G q v u) (pos : ∀ q v, v ≠ 0 → 0 < G q v v)
    (e f : OpenPartialHomeomorph M V)
    (he : ContMDiffOn Iv I ∞ e.symm e.target) (he' : ContMDiffOn I Iv ∞ e e.source)
    (hf : ContMDiffOn I Iv ∞ f f.source) (hf' : ContMDiffOn Iv I ∞ f.symm f.target)
    (z : V) (hz : z ∈ (e.symm.trans f).source) :
    MetricOverlapAt (nativeChartMatrix I G e) (nativeChartMatrix I G f) (e.symm.trans f) z := by
  let T := e.symm.trans f
  have sm : ContMDiffOn Iv Iv ∞ T T.source := hf.comp (he.mono inter_subset_left) inter_subset_right
  have htz := f.map_source hz.2
  refine ⟨contMDiffAt_iff_contDiffAt.mp (sm.contMDiffAt (T.open_source.mem_nhds hz)),?_,?_,?_,?_,?_,?_⟩
  · exact fun i j => (native_matrix_smooth I G hg e he z hz.1 i j).differentiableAt (by simp)
  · exact fun i j => (native_matrix_smooth I G hg f hf' _ htz i j).differentiableAt (by simp)
  · exact (native_matrix_positive I G sym pos e he he' _ hz.1).det_pos.ne'
  · exact (native_matrix_positive I G sym pos f hf' hf _ htz).det_pos.ne'
  · exact Eventually.of_forall fun y => by ext i j; exact sym _ _ _
  · filter_upwards [T.open_source.mem_nhds hz] with y hy
    exact original_chart_metric_transition I G e f he hf hf' y hy
#print axioms intrinsic_spray_overlap
end KnotHolonomy.ContractRevision20261117.SourceForward0306.DG02
