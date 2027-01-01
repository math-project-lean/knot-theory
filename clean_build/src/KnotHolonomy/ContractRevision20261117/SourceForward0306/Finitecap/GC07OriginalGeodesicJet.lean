import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC07OriginalMetricChartTransition
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open Set Filter Bundle Manifold Matrix
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC07
open GC02 GC03 GC04
variable {m : ℕ} {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [TopologicalSpace M] [ChartedSpace H M]
local notation "V" => Coord m
local notation "Iv" => 𝓘(ℝ,V)
/-- The metric transition is derived from the single original tensor.
The curve may meet the endpoints of the entire comparison interval. -/
theorem original_chart_geodesic_jet (G : FibreTensor (M := M) I) (e f : OpenPartialHomeomorph M V)
    (he : ContMDiffOn Iv I ∞ e.symm e.target) (hf : ContMDiffOn I Iv ∞ f f.source)
    (hf' : ContMDiffOn Iv I ∞ f.symm f.target)
    (Y : ℝ → Phase m) :
    let g := nativeChartMatrix I G e
    let h := nativeChartMatrix I G f
    let T := e.symm.trans f
    (∀ q ∈ e.target, ∀ i j, DifferentiableAt ℝ (fun z => g z i j) q) →
    (∀ q ∈ f.target, ∀ i j, DifferentiableAt ℝ (fun z => h z i j) q) →
    (∀ q ∈ e.target, (g q).PosDef) → (∀ q ∈ f.target, (h q).PosDef) →
    (∀ t ∈ Icc (0:ℝ) 1, (Y t).1 ∈ T.source ∧ HasDerivAt Y (spray g (Y t)) t) →
    ∀ t ∈ Icc (0:ℝ) 1,
      HasDerivAt (fun s => tangentChange T (Y s)) (spray h (tangentChange T (Y t))) t ∧
      f.symm (tangentChange T (Y t)).1 = e.symm (Y t).1 := by
  intro g h T dg dh pg ph eq t ht
  obtain ⟨hz,ds⟩ := eq t ht
  have hq := f.map_source hz.2
  have tsm : ContMDiffOn Iv Iv ∞ T T.source := hf.comp (he.mono inter_subset_left) inter_subset_right
  refine ⟨tangent_change_ode ?_ ds,f.left_inv hz.2⟩
  refine ⟨contMDiffAt_iff_contDiffAt.mp (tsm.contMDiffAt (T.open_source.mem_nhds hz)),
    dg _ hz.1,dh _ hq,(pg _ hz.1).det_pos.ne',(ph _ hq).det_pos.ne',?_,?_⟩
  · filter_upwards [f.open_target.mem_nhds hq] with x hx
    ext i j
    simpa [Matrix.conjTranspose_apply] using congrFun (congrFun (ph x hx).isHermitian i) j
  · filter_upwards [T.open_source.mem_nhds hz] with z ha
    exact original_chart_metric_transition I G e f he hf hf' z ha
#print axioms original_chart_geodesic_jet
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC07
