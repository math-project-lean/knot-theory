import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02MetricLength
noncomputable section
set_option autoImplicit false
open Set Filter MeasureTheory
open scoped Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry

def segmentMetricLength (g : CoordinateMetric) (x y : Model 4) : ℝ :=
  coordinateMetricLength g (nativeSegment x y) (fun _ => y-x)

theorem segment_position_velocity_compact (c x y : Model 4) (r : ℝ)
    (hx : x∈Metric.closedBall c r) (hy : y∈Metric.closedBall c r)
    (t : ℝ) (ht : t∈Icc (0:ℝ) 1) :
    (nativeSegment x y t,y-x)∈Metric.closedBall c r ×ˢ Metric.closedBall (0:Model 4) (2*r) := by
  constructor
  · exact (convex_closedBall c r) hx hy (sub_nonneg.mpr ht.2) ht.1 (by ring)
  · change dist (y-x) 0≤2*r
    rw [dist_zero_right,←dist_eq_norm]
    have h := dist_triangle y c x
    have hx' : dist c x≤r := by simpa only [Metric.mem_closedBall,dist_comm] using hx
    have hy' : dist y c≤r := hy
    linarith

/-- Segment lengths use the SAME variable metric and the actual velocity y-x.
The compact position/velocity bound is generated from the fixed coordinate ball. -/
theorem segmentMetricLength_tendsto (g : CoordinateMetric) (c : Model 4) (r : ℝ)
    (hg : ContinuousOn (fun z : Model 4 × Model 4 => g z.1 z.2 z.2)
      (Metric.closedBall c r ×ˢ Metric.closedBall (0:Model 4) (2*r)))
    (x y : Model 4) (xn yn : ℕ → Model 4)
    (hx : x∈Metric.closedBall c r) (hy : y∈Metric.closedBall c r)
    (hxn : ∀n,xn n∈Metric.closedBall c r) (hyn : ∀n,yn n∈Metric.closedBall c r)
    (hxl : Tendsto xn atTop (𝓝 x)) (hyl : Tendsto yn atTop (𝓝 y)) :
    Tendsto (fun n => segmentMetricLength g (xn n) (yn n)) atTop
      (𝓝 (segmentMetricLength g x y)) := by
  apply coordinateMetricLength_tendsto g _ ((isCompact_closedBall c r).prod (isCompact_closedBall (0:Model 4) (2*r))) hg
  · intro n
    have hs : Continuous (nativeSegment (xn n) (yn n)) := by
      unfold nativeSegment
      fun_prop
    exact (hs.prodMk continuous_const).continuousOn
  · intro n t ht
    exact segment_position_velocity_compact c _ _ r (hxn n) (hyn n) t ht
  · intro t ht
    have hs : Tendsto (fun n => nativeSegment (xn n) (yn n) t) atTop (𝓝 (nativeSegment x y t)) := by
      exact ((hxl.const_smul (1-t)).add (hyl.const_smul t))
    exact hs.prodMk_nhds (hyl.sub hxl)
  · intro t ht
    exact segment_position_velocity_compact c x y r hx hy t ht

/-- The two smooth pieces of the actual waypoint detours have convergent
variable-metric total lengths. No Euclidean-metric substitution is made. -/
theorem detourMetricLength_tendsto (g : CoordinateMetric) (c : Model 4) (r : ℝ)
    (hg : ContinuousOn (fun z : Model 4 × Model 4 => g z.1 z.2 z.2)
      (Metric.closedBall c r ×ˢ Metric.closedBall (0:Model 4) (2*r)))
    (x y m : Model 4) (wn : ℕ → Model 4)
    (hx : x∈Metric.closedBall c r) (hy : y∈Metric.closedBall c r) (hm : m∈Metric.closedBall c r)
    (hwn : ∀n,wn n∈Metric.closedBall c r) (hwl : Tendsto wn atTop (𝓝 m)) :
    Tendsto (fun n => segmentMetricLength g x (wn n)+segmentMetricLength g (wn n) y) atTop
      (𝓝 (segmentMetricLength g x m+segmentMetricLength g m y)) := by
  exact (segmentMetricLength_tendsto g c r hg x m (fun _=>x) wn hx hm (fun _=>hx) hwn tendsto_const_nhds hwl).add
    (segmentMetricLength_tendsto g c r hg m y wn (fun _=>y) hm hy hwn (fun _=>hy) hwl tendsto_const_nhds)
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.segmentMetricLength_tendsto
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.detourMetricLength_tendsto
