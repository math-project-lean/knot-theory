import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02CurveAvoidance
noncomputable section
set_option autoImplicit false
open Set Filter MeasureTheory
open scoped Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry

theorem polygonMetricLength_join (g : CoordinateMetric) (x m y : Model 4) (xs ys : List (Model 4)) :
    polygonMetricLength g x (xs++m::ys) y =
      polygonMetricLength g x xs m+polygonMetricLength g m ys y := by
  induction xs generalizing x with
  | nil => rfl
  | cons a xs ih => simp [polygonMetricLength,ih,add_assoc]

/-- The unpunctured polygonization does not impose any condition on the
normal component of its endpoints. This permits subdivision breakpoints on
the axis before the single global finite perturbation. -/
theorem actualCurve_exists_full_polygon_length (g : CoordinateMetric) (c : Model 4) (r : ℝ)
    (hg : ContinuousOn (fun z : Model 4×Model 4=>g z.1 z.2 z.2)
      (Metric.closedBall c r ×ˢ (univ : Set (Model 4))))
    (f v : ℝ→Model 4) (hf : ∀s∈Icc (0:ℝ) 1,HasDerivAt f (v s) s)
    (hv : ContinuousOn v (Icc (0:ℝ) 1)) (hfball : ∀s∈Icc (0:ℝ) 1,f s∈Metric.ball c r)
    (ε : ℝ) (hε : 0<ε) :
    ∃ms : List (Model 4), ms≠[] ∧ (∀m∈ms,m∈Metric.ball c r) ∧
      dist (polygonMetricLength g (f 0) ms (f 1)) (coordinateMetricLength g f v)<ε := by
  obtain ⟨N,hN⟩ := Metric.tendsto_atTop.mp
    (actualCurve_finitePolygon_length_tendsto g c r hg f v hf hv hfball) ε hε
  let n := N+1
  let ms := interiorMeshVertices (fun k=>f (meshNode n k)) n
  refine ⟨ms,?_,?_,hN n (by dsimp [n]; omega)⟩
  · intro he
    have hl := interiorMeshVertices_length (fun k=>f (meshNode n k)) n
    change ms.length=n at hl
    rw [he] at hl
    simp only [List.length_nil] at hl
    dsimp [n] at hl
    omega
  · intro m hm
    obtain ⟨k,hk,hkn,hku⟩ := interiorMeshVertices_mem _ n m hm
    rw [hku]
    exact hfball _ (actualMeshNode_mem n k (by omega))

/-- A finite nonempty piecewise C1 path in the actual coordinate ball.
Each piece is parametrized on [0,1]; common endpoints are literal indices,
not a choice of replacement points. Axis-valued joints are permitted. -/
inductive ActualPiecewiseCurve (c : Model 4) (r : ℝ) : Model 4→Model 4→Type
  | single (f v : ℝ→Model 4)
      (hf : ∀s∈Icc (0:ℝ) 1,HasDerivAt f (v s) s)
      (hv : ContinuousOn v (Icc (0:ℝ) 1))
      (hb : ∀s∈Icc (0:ℝ) 1,f s∈Metric.ball c r) : ActualPiecewiseCurve c r (f 0) (f 1)
  | join {x m y : Model 4} (a : ActualPiecewiseCurve c r x m)
      (b : ActualPiecewiseCurve c r m y) : ActualPiecewiseCurve c r x y

def ActualPiecewiseCurve.length {c x y : Model 4} {r : ℝ} (g : CoordinateMetric)
    (a : ActualPiecewiseCurve c r x y) : ℝ :=
  match a with
  | .single f v _ _ _ => coordinateMetricLength g f v
  | .join a b => a.length g+b.length g

theorem ActualPiecewiseCurve.endpoints {c x y : Model 4} {r : ℝ}
    (a : ActualPiecewiseCurve c r x y) : x∈Metric.ball c r ∧ y∈Metric.ball c r := by
  induction a with
  | single f v hf hv hb => exact ⟨hb 0 (by constructor <;> norm_num),hb 1 (by constructor <;> norm_num)⟩
  | join a b ha hb => exact ⟨ha.1,hb.2⟩

theorem ActualPiecewiseCurve.full_polygon_approx {c x y : Model 4} {r : ℝ}
    (a : ActualPiecewiseCurve c r x y) (g : CoordinateMetric)
    (hg : ContinuousOn (fun z : Model 4×Model 4=>g z.1 z.2 z.2)
      (Metric.closedBall c r ×ˢ (univ : Set (Model 4))))
    (ε : ℝ) (hε : 0<ε) :
    ∃ms : List (Model 4),ms≠[] ∧ (∀m∈ms,m∈Metric.ball c r) ∧
      dist (polygonMetricLength g x ms y) (a.length g)<ε := by
  induction a generalizing ε with
  | single f v hf hv hb => exact actualCurve_exists_full_polygon_length g c r hg f v hf hv hb ε hε
  | @join x m y a b ha hb =>
    obtain ⟨xs,hxs,hxb,hxl⟩ := ha (ε/2) (by positivity)
    obtain ⟨ys,hys,hyb,hyl⟩ := hb (ε/2) (by positivity)
    refine ⟨xs++m::ys,by simp,?_,?_⟩
    · intro z hz
      simp only [List.mem_append,List.mem_cons] at hz
      rcases hz with hz|hz|hz
      · exact hxb z hz
      · subst z; exact a.endpoints.2
      · exact hyb z hz
    · rw [polygonMetricLength_join,ActualPiecewiseCurve.length]
      have h := dist_add_add_le (polygonMetricLength g x xs m) (polygonMetricLength g m ys y)
        (a.length g) (b.length g)
      linarith
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.ActualPiecewiseCurve.full_polygon_approx
