import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02PiecewisePolygon
noncomputable section
set_option autoImplicit false
open Set Filter MeasureTheory
open scoped Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDGeometry

/-- Axis avoidance is performed once on the assembled finite polygon, so no
punctured condition is imposed on the original subdivision joints. -/
theorem ActualPiecewiseCurve.punctured_polygon_approx {c x y : Model 4} {r : ℝ}
    (a : ActualPiecewiseCurve c r x y) (g : CoordinateMetric)
    (hg : ContinuousOn (fun z : Model 4×Model 4=>g z.1 z.2 z.2)
      (Metric.closedBall c r ×ˢ (univ : Set (Model 4))))
    (hx0 : normalProjection x≠0) (hy0 : normalProjection y≠0)
    (ε : ℝ) (hε : 0<ε) :
    ∃ws : List (Model 4),PuncturedPolygon c r x ws y ∧
      dist (polygonMetricLength g x ws y) (a.length g)<ε := by
  obtain ⟨ms,hne,hms,happrox⟩ := a.full_polygon_approx g hg (ε/2) (by positivity)
  obtain ⟨ws,hpoly,hclose,hlim⟩ := exists_actual_punctured_polygon_length_sequence g c x y r
    (hg.mono (fun z hz=>⟨hz.1,mem_univ _⟩)) ms hne a.endpoints.1 a.endpoints.2 hms hx0 hy0
  obtain ⟨N,hN⟩ := Metric.tendsto_atTop.mp hlim (ε/2) (by positivity)
  refine ⟨ws N,hpoly N,?_⟩
  have hp := hN N (le_refl _)
  have ht := dist_triangle (polygonMetricLength g x (ws N) y) (polygonMetricLength g x ms y) (a.length g)
  linarith
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.ActualPiecewiseCurve.punctured_polygon_approx
