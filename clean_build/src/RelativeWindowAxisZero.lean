import OriginalOutgoingRegularMetricReadback
noncomputable section
set_option autoImplicit false
open Set Filter Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [LocallyCompactSpace M] [T2Space M] [SigmaCompactSpace M]
theorem actualRelativeWindow_eventually_small
    (G : ∀ q : M, TangentSpace I q →L[ℝ] TangentSpace I q →L[ℝ] ℝ)
    (pos : ∀ q v,v≠0 → 0<G q v v)
    (cg : Continuous (fun z : TangentBundle I M => G z.proj z.2 z.2))
    (U : Set M) (op : IsOpen U) (a : M) (ha : a∈U) (C : ℕ → M)
    (hC : Tendsto (fun j => ambientIntrinsic I G univ a (C j)) atTop (𝓝 0)) :
    ∀ ε : ℝ, 0<ε → ∀ᶠ j in atTop, ambientIntrinsic I G U a (C j)<ENNReal.ofReal ε := by
  intro ε he
  obtain ⟨V,_,va,_,R,hr,localize⟩ := locallyCompactManifoldActualEscape I G pos cg a U op ha
  have small := hC.eventually (isOpen_Iio.mem_nhds (show (0:ENNReal)<ENNReal.ofReal (min R ε) by
    exact ENNReal.ofReal_pos.mpr (lt_min hr he)))
  filter_upwards [small] with j hj
  obtain ⟨l,hl⟩ := iInf_lt_iff.mp hj
  have lr : l.val<min R ε := (ENNReal.ofReal_lt_ofReal_iff (lt_min hr he)).mp hl
  have leg := localize a va (C j) l.val l.property (lr.trans_le (min_le_left _ _))
  exact (iInf_le (fun z : {k : ℝ // ambientPathLength I G U a (C j) k} => ENNReal.ofReal z.val)
    ⟨l.val,leg⟩).trans_lt ((ENNReal.ofReal_lt_ofReal_iff he).mpr (lr.trans_le (min_le_right _ _)))
#print axioms actualRelativeWindow_eventually_small
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
