import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02MeshIntegrable
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02PolygonPerturbLength
noncomputable section
set_option autoImplicit false
open Set Filter MeasureTheory
open scoped Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry

def interiorMeshVertices (u : ℕ→Model 4) : ℕ→List (Model 4)
  | 0 => []
  | n+1 => interiorMeshVertices u n ++ [u (n+1)]

theorem polygonMetricLength_append_one (g : CoordinateMetric) (x y z : Model 4) (ms : List (Model 4)) :
    polygonMetricLength g x (ms++[y]) z = polygonMetricLength g x ms y+segmentMetricLength g y z := by
  induction ms generalizing x with
  | nil => simp [polygonMetricLength]
  | cons m ms ih => simp [polygonMetricLength,ih,add_assoc]

theorem interiorMeshVertices_length (u : ℕ→Model 4) (n : ℕ) : (interiorMeshVertices u n).length=n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [interiorMeshVertices,ih]

theorem polygonMetricLength_mesh_sum (g : CoordinateMetric) (u : ℕ→Model 4) (n : ℕ) :
    polygonMetricLength g (u 0) (interiorMeshVertices u n) (u (n+1)) =
      ∑k∈Finset.range (n+1),segmentMetricLength g (u k) (u (k+1)) := by
  induction n with
  | zero => simp [interiorMeshVertices,polygonMetricLength]
  | succ n ih =>
    rw [interiorMeshVertices,polygonMetricLength_append_one,ih]
    exact (Finset.sum_range_succ (fun k=>segmentMetricLength g (u k) (u (k+1))) (n+1)).symm

theorem actualMesh_polygon_length (g : CoordinateMetric) (c : Model 4) (r : ℝ)
    (hg : ContinuousOn (fun z : Model 4×Model 4=>g z.1 z.2 z.2)
      (Metric.closedBall c r ×ˢ (univ : Set (Model 4))))
    (f v : ℝ→Model 4) (hf : ∀s∈Icc (0:ℝ) 1,HasDerivAt f (v s) s)
    (hv : ContinuousOn v (Icc (0:ℝ) 1)) (hfball : ∀s∈Icc (0:ℝ) 1,f s∈Metric.ball c r)
    (n : ℕ) :
    polygonMetricLength g (f 0) (interiorMeshVertices (fun k=>f (meshNode n k)) n) (f 1) =
      coordinateMetricLength g (actualMeshPosition f n)
        (fun t=>actualChordVelocity f (meshLeft n t) (meshRight n t)) := by
  have h := polygonMetricLength_mesh_sum g (fun k=>f (meshNode n k)) n
  simp only [actualMeshNode_zero,actualMeshNode_terminal] at h
  rw [h]
  exact actualMesh_length_finite_sum g c r hg f v hf hv hfball n

theorem actualCurve_finitePolygon_length_tendsto (g : CoordinateMetric) (c : Model 4) (r : ℝ)
    (hg : ContinuousOn (fun z : Model 4×Model 4=>g z.1 z.2 z.2)
      (Metric.closedBall c r ×ˢ (univ : Set (Model 4))))
    (f v : ℝ→Model 4) (hf : ∀s∈Icc (0:ℝ) 1,HasDerivAt f (v s) s)
    (hv : ContinuousOn v (Icc (0:ℝ) 1)) (hfball : ∀s∈Icc (0:ℝ) 1,f s∈Metric.ball c r) :
    Tendsto (fun n=>polygonMetricLength g (f 0)
      (interiorMeshVertices (fun k=>f (meshNode n k)) n) (f 1)) atTop
      (𝓝 (coordinateMetricLength g f v)) := by
  simpa only [actualMesh_polygon_length g c r hg f v hf hv hfball] using
    actualCurve_polygonMetricLength_tendsto g c r hg f v hf hv hfball
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.actualMesh_polygon_length
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.actualCurve_finitePolygon_length_tendsto
