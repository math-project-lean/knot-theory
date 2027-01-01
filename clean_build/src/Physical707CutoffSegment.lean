import Physical705ChartSmallDiameter
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

def cutoffModelSegment (u v : E) (t : ℝ) := u+Real.smoothTransition t • (v-u)
def cutoffChartSegment (e : PartialEquiv M E) (u v : E) (t : ℝ) := e.symm (cutoffModelSegment u v t)

theorem cutoffModelSegment_mem {C : Set E} (cv : Convex ℝ C) {u v : E} (hu : u∈C) (hv : v∈C) (t : ℝ) :
    cutoffModelSegment u v t ∈ C :=
  cv.add_smul_sub_mem hu hv ⟨Real.smoothTransition.nonneg t,Real.smoothTransition.le_one t⟩

theorem cutoffModelSegment_smooth (u v : E) :
    ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,E) ∞ (cutoffModelSegment u v) := by
  apply ContDiff.contMDiff
  exact contDiff_const.add (Real.smoothTransition.contDiff.smul contDiff_const)

theorem cutoffChartSegment_endpoints (e : PartialEquiv M E) (u v : E) :
    cutoffChartSegment e u v 0=e.symm u ∧ cutoffChartSegment e u v 1=e.symm v := by
  simp [cutoffChartSegment,cutoffModelSegment,Real.smoothTransition.zero,Real.smoothTransition.one]

theorem cutoffChartSegment_smooth (e : PartialEquiv M E)
    (hi : ContMDiffOn 𝓘(ℝ,E) I ∞ e.symm e.target) {C : Set E}
    (cv : Convex ℝ C) (sub : C⊆e.target) {u v : E} (hu : u∈C) (hv : v∈C) :
    ContMDiff 𝓘(ℝ,ℝ) I ∞ (cutoffChartSegment e u v) := by
  apply contMDiffOn_univ.mp
  exact hi.comp (cutoffModelSegment_smooth u v).contMDiffOn
    (fun t _=>sub (cutoffModelSegment_mem cv hu hv t))

theorem cutoffChartSegment_carrier (e : PartialEquiv M E) {C : Set E}
    (cv : Convex ℝ C) (sub : C⊆e.target) {u v : E} (hu : u∈C) (hv : v∈C) :
    MapsTo (cutoffChartSegment e u v) univ e.source := by
  intro t _
  exact e.map_target (sub (cutoffModelSegment_mem cv hu hv t))

theorem actualExtChartCutoffPath (p : M) {C : Set E}
    (cv : Convex ℝ C) (sub : C⊆(extChartAt I p).target) {u v : E} (hu : u∈C) (hv : v∈C) :
    ContMDiff 𝓘(ℝ,ℝ) I ∞ (cutoffChartSegment (extChartAt I p) u v) ∧
    MapsTo (cutoffChartSegment (extChartAt I p) u v) univ (extChartAt I p).source := by
  exact ⟨cutoffChartSegment_smooth I (extChartAt I p) (contMDiffOn_extChartAt_symm p) cv sub hu hv,
    cutoffChartSegment_carrier (extChartAt I p) cv sub hu hv⟩
#print axioms cutoffModelSegment_mem
#print axioms cutoffModelSegment_smooth
#print axioms cutoffChartSegment_endpoints
#print axioms cutoffChartSegment_smooth
#print axioms cutoffChartSegment_carrier
#print axioms actualExtChartCutoffPath
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
