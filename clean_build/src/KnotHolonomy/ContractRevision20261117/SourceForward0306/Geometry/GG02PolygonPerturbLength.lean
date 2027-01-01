import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02FinitePolygon
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02SegmentLength
noncomputable section
set_option autoImplicit false
open Set Filter
open scoped Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDGeometry

def polygonMetricLength (g : CoordinateMetric) (x : Model 4) : List (Model 4) → Model 4 → ℝ
  | [],y => segmentMetricLength g x y
  | m::ms,y => segmentMetricLength g x m+polygonMetricLength g m ms y

private theorem point_limit_of_inverse_bound (wn : ℕ→Model 4) (m : Model 4)
    (h : ∀n,dist (wn n) m<1/((n:ℝ)+1)) : Tendsto wn atTop (𝓝 m) := by
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨N,hN⟩ := exists_nat_gt (1/ε)
  refine ⟨N,?_⟩
  intro n hn
  have hnreal : (N:ℝ)≤(n:ℝ) := by exact_mod_cast hn
  have hNmul : 1<(N:ℝ)*ε := (div_lt_iff₀ hε).mp hN
  have hsmall : 1/((n:ℝ)+1)<ε := (div_lt_iff₀ (by positivity)).mpr (by nlinarith)
  exact (h n).trans hsmall

private theorem forall2_cons_decompose {R : Model 4→Model 4→Prop}
    {ws ms : List (Model 4)} {m : Model 4} (h : List.Forall₂ R ws (m::ms)) :
    ∃w zs,ws=w::zs ∧ R w m ∧ List.Forall₂ R zs ms := by
  cases h with
  | cons hw hz => exact ⟨_,_,rfl,hw,hz⟩

theorem polygonMetricLength_tendsto (g : CoordinateMetric) (c : Model 4) (r : ℝ)
    (hg : ContinuousOn (fun z : Model 4×Model 4=>g z.1 z.2 z.2)
      (Metric.closedBall c r ×ˢ Metric.closedBall (0:Model 4) (2*r)))
    (ms : List (Model 4)) (hms : ∀m∈ms,m∈Metric.closedBall c r)
    (x y : Model 4) (xn yn : ℕ→Model 4) (wsn : ℕ→List (Model 4))
    (hx : x∈Metric.closedBall c r) (hy : y∈Metric.closedBall c r)
    (hxn : ∀n,xn n∈Metric.closedBall c r) (hyn : ∀n,yn n∈Metric.closedBall c r)
    (hxl : Tendsto xn atTop (𝓝 x)) (hyl : Tendsto yn atTop (𝓝 y))
    (hw : ∀(n : ℕ),List.Forall₂ (fun w m=>dist w m<1/((n:ℝ)+1) ∧ w∈Metric.closedBall c r) (wsn n) ms) :
    Tendsto (fun n=>polygonMetricLength g (xn n) (wsn n) (yn n)) atTop
      (𝓝 (polygonMetricLength g x ms y)) := by
  induction ms generalizing x xn wsn with
  | nil =>
    have hw0 (n : ℕ) : wsn n=[] := by
      have hlen := (hw n).length_eq
      cases hs : wsn n with
      | nil => rfl
      | cons a zs => simp [hs] at hlen
    simp only [hw0,polygonMetricLength]
    exact segmentMetricLength_tendsto g c r hg x y xn yn hx hy hxn hyn hxl hyl
  | cons m ms ih =>
    have hdec (n : ℕ) := forall2_cons_decompose (hw n)
    choose wn zsn hident hwhead hwtail using hdec
    have hml : Tendsto wn atTop (𝓝 m) := point_limit_of_inverse_bound wn m (fun n=>(hwhead n).1)
    have hm : m∈Metric.closedBall c r := hms m (by simp)
    have hfirst := segmentMetricLength_tendsto g c r hg x m xn wn hx hm hxn
      (fun n=>(hwhead n).2) hxl hml
    have htail := ih (fun q hq=>hms q (by simp [hq])) m wn zsn hm
      (fun n=>(hwhead n).2) hml hwtail
    simp only [hident,polygonMetricLength]
    exact hfirst.add htail

/-- Actual endpoint-fixed punctured polygons with total SAME metric length
converging to an arbitrary finite original polygon, even with axis vertices. -/
theorem exists_actual_punctured_polygon_length_sequence (g : CoordinateMetric)
    (c x y : Model 4) (r : ℝ)
    (hg : ContinuousOn (fun z : Model 4×Model 4=>g z.1 z.2 z.2)
      (Metric.closedBall c r ×ˢ Metric.closedBall (0:Model 4) (2*r)))
    (ms : List (Model 4)) (hne : ms≠[])
    (hx : x∈Metric.ball c r) (hy : y∈Metric.ball c r) (hms : ∀m∈ms,m∈Metric.ball c r)
    (hx0 : normalProjection x≠0) (hy0 : normalProjection y≠0) :
    ∃wsn : ℕ→List (Model 4),
      (∀n,PuncturedPolygon c r x (wsn n) y) ∧
      (∀(n : ℕ),List.Forall₂ (fun w m=>dist w m<1/((n:ℝ)+1) ∧ w∈Metric.ball c r) (wsn n) ms) ∧
      Tendsto (fun n=>polygonMetricLength g x (wsn n) y) atTop (𝓝 (polygonMetricLength g x ms y)) := by
  have hex (n : ℕ) := exists_actual_subdivided_polygon_perturbation c x y r (1/((n:ℝ)+1)) ms
    hx hy hms hx0 hy0 (by positivity) hne
  choose wsn hclose hpoly using hex
  refine ⟨wsn,hpoly,hclose,?_⟩
  apply polygonMetricLength_tendsto g c r hg ms
    (fun m hm=>Metric.mem_closedBall.mpr (hms m hm).le) x y (fun _=>x) (fun _=>y) wsn
    (Metric.mem_closedBall.mpr hx.le) (Metric.mem_closedBall.mpr hy.le)
    (fun _=>Metric.mem_closedBall.mpr hx.le) (fun _=>Metric.mem_closedBall.mpr hy.le)
    tendsto_const_nhds tendsto_const_nhds
  intro n
  exact (hclose n).imp (fun w m h=>⟨h.1,Metric.mem_closedBall.mpr h.2.le⟩)
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.polygonMetricLength_tendsto
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.exists_actual_punctured_polygon_length_sequence
