import Relative819SmallDiameter
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [LocallyCompactSpace M] [T2Space M] [SigmaCompactSpace M]
theorem relative819_tendsto_zero
    (G : ∀ q : M,TangentSpace I q →L[ℝ] TangentSpace I q →L[ℝ] ℝ)
    (pos : ∀ q v,v≠0 → 0<G q v v)
    (cg : Continuous (fun z : TangentBundle I M=>G z.proj z.2 z.2))
    (F : Set M) (op : IsOpen F) (q : M) (hq : q∈F)
    {ι : Type*} (l : Filter ι) (a b : ι→M)
    (ha : Tendsto a l (𝓝 q)) (hb : Tendsto b l (𝓝 q)) :
    Tendsto (fun i=>ambientIntrinsic I G F (a i) (b i)) l (𝓝 0) := by
  apply ENNReal.tendsto_nhds_zero.mpr
  intro ε he
  by_cases ht : ε=⊤
  · simp only [ht,le_top,Filter.eventually_true]
  have hp : 0<ε.toReal := ENNReal.toReal_pos (ne_of_gt he) ht
  obtain ⟨U,ou,qu,_,small⟩ := relative819_small_diameter I G pos cg F op q hq ε.toReal hp
  filter_upwards [ha.eventually (ou.mem_nhds qu),hb.eventually (ou.mem_nhds qu)] with i hi hj
  have h := (small (a i) hi (b i) hj).le
  simpa only [ENNReal.ofReal_toReal ht] using h

#print axioms relative819_tendsto_zero
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
