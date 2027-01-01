import OriginalFullTopologyPair
import Incoming715LocalEscape
noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
open Set Filter Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [CompactSpace M] [T2Space M]
theorem relative827_zero_implies_original
    (G : ∀ q : M,TangentSpace I q →L[ℝ] TangentSpace I q →L[ℝ] ℝ)
    (pos : ∀ q v,v≠0 → 0<G q v v)
    (cg : Continuous (fun z : TangentBundle I M=>G z.proj z.2 z.2))
    (F : Set M) (q : M) {ι : Type*} (l : Filter ι) (a : ι→M)
    (hz : Tendsto (fun i=>ambientIntrinsic I G F (a i) q) l (𝓝 0)) :
    Tendsto a l (𝓝 q) := by
  have bound (i : ι) : ambientIntrinsic I G univ (a i) q≤ambientIntrinsic I G F (a i) q := by
    apply le_iInf
    intro r
    exact iInf_le_of_le ⟨r.val,ambientPathLength_mono I (subset_univ F) r.property⟩ le_rfl
  have hg : Tendsto (fun i=>ambientIntrinsic I G univ (a i) q) l (𝓝 0) := by
    apply ENNReal.tendsto_nhds_zero.mpr
    intro ε he
    filter_upwards [ENNReal.tendsto_nhds_zero.mp hz ε he] with i hi
    exact (bound i).trans hi
  have top := physicalTopologyEq I G pos cg
  let A := compactPhysicalEMetric I G pos cg
  have hh : Tendsto a l (@nhds M A.toPseudoEMetricSpace.toUniformSpace.toTopologicalSpace q) := by
    letI : PseudoEMetricSpace M := A.toPseudoEMetricSpace
    letI : EDist M := A.toPseudoEMetricSpace.toEDist
    letI : UniformSpace M := A.toPseudoEMetricSpace.toUniformSpace
    letI : TopologicalSpace M := A.toPseudoEMetricSpace.toUniformSpace.toTopologicalSpace
    exact tendsto_iff_edist_tendsto_0.mpr hg
  change Tendsto a l (@nhds M (compactPhysicalEMetric I G pos cg).toPseudoEMetricSpace.toUniformSpace.toTopologicalSpace q) at hh
  rw [top] at hh
  exact hh
#print axioms relative827_zero_implies_original
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
