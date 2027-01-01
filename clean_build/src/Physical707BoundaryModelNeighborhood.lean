import Physical707CutoffSegment
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
theorem actualBoundaryModelNeighborhood (p : M) :
    ∃ r : ℝ,0<r ∧
      IsCompact (Metric.closedBall (extChartAt I p p) r ∩ range I) ∧
      Convex ℝ (Metric.closedBall (extChartAt I p p) r ∩ range I) ∧
      (Metric.closedBall (extChartAt I p p) r ∩ range I) ⊆ (extChartAt I p).target := by
  obtain ⟨V,hV,sub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp (extChartAt_target_mem_nhdsWithin (I:=I) p)
  obtain ⟨s,hs,bs⟩ := Metric.mem_nhds_iff.mp hV
  refine ⟨s/2,by positivity,(isCompact_closedBall _ _).inter_right I.isClosed_range,
    (convex_closedBall _ _).inter I.convex_range,?_⟩
  intro q hq
  apply sub
  refine ⟨bs ?_,hq.2⟩
  have hd : dist q (extChartAt I p p)≤s/2 := Metric.mem_closedBall.mp hq.1
  exact Metric.mem_ball.mpr (by linarith)

theorem actualBoundaryNearPointsHaveSmoothPath (p : M) :
    ∃ r : ℝ,0<r ∧ ∀ u∈Metric.closedBall (extChartAt I p p) r ∩ range I,
      ∀ v∈Metric.closedBall (extChartAt I p p) r ∩ range I,
      ContMDiff 𝓘(ℝ,ℝ) I ∞ (cutoffChartSegment (extChartAt I p) u v) ∧
      MapsTo (cutoffChartSegment (extChartAt I p) u v) univ (extChartAt I p).source := by
  obtain ⟨r,hr,hc,cv,sub⟩ := actualBoundaryModelNeighborhood I p
  exact ⟨r,hr,fun _ hu _ hv=>actualExtChartCutoffPath I p cv sub hu hv⟩
#print axioms actualBoundaryModelNeighborhood
#print axioms actualBoundaryNearPointsHaveSmoothPath
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
