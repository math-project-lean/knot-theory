import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02MeshPolygon
noncomputable section
set_option autoImplicit false
open Set Filter MeasureTheory
open scoped Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDGeometry

theorem interiorMeshVertices_mem (u : ℕ→Model 4) (n : ℕ) (m : Model 4)
    (hm : m∈interiorMeshVertices u n) : ∃k,1≤k ∧ k≤n ∧ m=u k := by
  induction n with
  | zero => simp [interiorMeshVertices] at hm
  | succ n ih =>
    simp only [interiorMeshVertices,List.mem_append,List.mem_singleton] at hm
    rcases hm with hm|hm
    · obtain ⟨k,hk,hkn,hku⟩ := ih hm
      exact ⟨k,hk,by omega,hku⟩
    · exact ⟨n+1,by omega,le_refl _,hm⟩

/-- Every actual C1 curve in the full normal ball with punctured endpoints
admits endpoint-fixed finite smooth affine pieces avoiding the axis, with
arbitrarily close length in the very same local metric. -/
theorem actualCurve_exists_punctured_polygon_length (g : CoordinateMetric) (c : Model 4) (r : ℝ)
    (hg : ContinuousOn (fun z : Model 4×Model 4=>g z.1 z.2 z.2)
      (Metric.closedBall c r ×ˢ (univ : Set (Model 4))))
    (f v : ℝ→Model 4) (hf : ∀s∈Icc (0:ℝ) 1,HasDerivAt f (v s) s)
    (hv : ContinuousOn v (Icc (0:ℝ) 1)) (hfball : ∀s∈Icc (0:ℝ) 1,f s∈Metric.ball c r)
    (h0 : normalProjection (f 0)≠0) (h1 : normalProjection (f 1)≠0)
    (ε : ℝ) (hε : 0<ε) :
    ∃ws : List (Model 4), PuncturedPolygon c r (f 0) ws (f 1) ∧
      dist (polygonMetricLength g (f 0) ws (f 1)) (coordinateMetricLength g f v)<ε := by
  have hhalf : 0<ε/2 := by positivity
  obtain ⟨N,hN⟩ := Metric.tendsto_atTop.mp
    (actualCurve_finitePolygon_length_tendsto g c r hg f v hf hv hfball) (ε/2) hhalf
  let n := N+1
  let ms := interiorMeshVertices (fun k=>f (meshNode n k)) n
  have hne : ms≠[] := by
    intro he
    have hl := interiorMeshVertices_length (fun k=>f (meshNode n k)) n
    change ms.length=n at hl
    rw [he] at hl
    simp only [List.length_nil] at hl
    dsimp [n] at hl
    omega
  have hms : ∀m∈ms,m∈Metric.ball c r := by
    intro m hm
    obtain ⟨k,hk,hkn,hku⟩ := interiorMeshVertices_mem _ n m hm
    rw [hku]
    exact hfball _ (actualMeshNode_mem n k (by omega))
  obtain ⟨ws,hpoly,hclose,hlim⟩ := exists_actual_punctured_polygon_length_sequence g c (f 0) (f 1) r
    (hg.mono (fun z hz=>⟨hz.1,mem_univ _⟩)) ms hne
    (hfball 0 (by constructor <;> norm_num)) (hfball 1 (by constructor <;> norm_num)) hms h0 h1
  obtain ⟨M,hM⟩ := Metric.tendsto_atTop.mp hlim (ε/2) hhalf
  refine ⟨ws M,hpoly M,?_⟩
  have hfirst := hM M (le_refl _)
  have hsecond := hN n (by dsimp [n]; omega)
  have htri := dist_triangle (polygonMetricLength g (f 0) (ws M) (f 1))
    (polygonMetricLength g (f 0) ms (f 1)) (coordinateMetricLength g f v)
  change dist (polygonMetricLength g (f 0) ms (f 1)) (coordinateMetricLength g f v)<ε/2 at hsecond
  linarith
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.actualCurve_exists_punctured_polygon_length
