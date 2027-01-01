import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02PiecewiseAvoidance
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry

theorem actualEdgeCurve_exists {c x y : Model 4} {r : ℝ} (h : PuncturedEdge c r x y)
    (g : CoordinateMetric) : ∃a : ActualPiecewiseCurve c r x y,a.length g=segmentMetricLength g x y := by
  have hex : ∃a : ActualPiecewiseCurve c r (nativeSegment x y 0) (nativeSegment x y 1),
      a.length g=segmentMetricLength g x y :=
    ⟨ActualPiecewiseCurve.single (nativeSegment x y) (fun _=>y-x)
      (fun s _=>nativeSegment_hasDerivAt x y s) continuousOn_const (fun s hs=>(h s hs).1),rfl⟩
  rw [nativeSegment_initial,nativeSegment_terminal] at hex
  exact hex

/-- The produced punctured polygons are genuine piecewise smooth paths,
not merely lists with an assigned surrogate cost. -/
theorem puncturedPolygon_actualCurve {c x y : Model 4} {r : ℝ} (g : CoordinateMetric)
    (ms : List (Model 4)) (h : PuncturedPolygon c r x ms y) :
    ∃a : ActualPiecewiseCurve c r x y,a.length g=polygonMetricLength g x ms y := by
  induction ms generalizing x with
  | nil => exact actualEdgeCurve_exists h g
  | cons m ms ih =>
    obtain ⟨b,hb⟩ := ih h.2
    obtain ⟨a,ha⟩ := actualEdgeCurve_exists h.1 g
    refine ⟨.join a b,?_⟩
    simp only [ActualPiecewiseCurve.length,ha,hb,polygonMetricLength]

theorem coordinateMetricLength_nonneg (g : CoordinateMetric) (f v : ℝ→Model 4) :
    0≤coordinateMetricLength g f v := by
  exact integral_nonneg (fun _=>Real.sqrt_nonneg _)

theorem ActualPiecewiseCurve.length_nonneg {c x y : Model 4} {r : ℝ}
    (a : ActualPiecewiseCurve c r x y) (g : CoordinateMetric) : 0≤a.length g := by
  induction a with
  | single f v hf hv hb => exact coordinateMetricLength_nonneg g f v
  | join a b ha hb => exact add_nonneg ha hb

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.puncturedPolygon_actualCurve
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.ActualPiecewiseCurve.length_nonneg
