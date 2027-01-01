import RelativeWindowAxisZero
noncomputable section
set_option autoImplicit false
open Set Filter Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
theorem ofReal_eventually_small_tendsto_zero {f : ℕ → ENNReal}
    (h : ∀ ε : ℝ,0<ε → ∀ᶠ j in atTop,f j<ENNReal.ofReal ε) : Tendsto f atTop (𝓝 0) := by
  apply ENNReal.tendsto_nhds_zero.mpr
  intro ε he
  by_cases ht : ε=⊤
  · subst ε
    exact Filter.Eventually.of_forall (fun _ => le_top)
  · have pos := ENNReal.toReal_pos (ne_of_gt he) ht
    filter_upwards [h ε.toReal pos] with j hj
    rw [ENNReal.ofReal_toReal ht] at hj
    exact hj.le
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [LocallyCompactSpace M] [T2Space M] [SigmaCompactSpace M]
theorem actualRelativeWindow_tendsto_zero
    (G : ∀ q : M, TangentSpace I q →L[ℝ] TangentSpace I q →L[ℝ] ℝ)
    (pos : ∀ q v,v≠0 → 0<G q v v)
    (cg : Continuous (fun z : TangentBundle I M => G z.proj z.2 z.2))
    (U : Set M) (op : IsOpen U) (a : M) (ha : a∈U) (C : ℕ → M)
    (hC : Tendsto (fun j => ambientIntrinsic I G univ a (C j)) atTop (𝓝 0)) :
    Tendsto (fun j => ambientIntrinsic I G U a (C j)) atTop (𝓝 0) :=
  ofReal_eventually_small_tendsto_zero (actualRelativeWindow_eventually_small I G pos cg U op a ha C hC)
#print axioms actualRelativeWindow_tendsto_zero
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
