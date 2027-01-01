import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25MixedDistanceAnchorHessian
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter
open scoped Topology ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC06
open GC03 GC04 GC05
variable {m : ℕ}
variable {g : MetricCoeff m} {K I O : Set (Coord m)} {D : GC03Data g K I O}
theorem actual_mixed_anchor_nondegenerate (A : GC04Data D) (B : GC05Data D) (C : GC06Data B)
    (hKI : K ⊆ I) (hi : IsOpen I) (hio : I ⊆ O)
    (hs : ∀ p ∈ I, ∀ i j, ContDiffAt ℝ ∞ (fun y => g y i j) p) (hp : ∀ p ∈ I, (g p).PosDef)
    (c : Coord m) (hc : c∈interior K) (v : Coord m) (hv : v≠0) :
    fderiv ℝ (fderiv ℝ (normalSquare B)) (c,c) (v,0) (0,v) < 0 := by
  have diag (p) (pk : p∈K) : (p,p)∈B.chart.target := by
    have src : (p,0) ∈ B.chart.source := B.source_eq ▸ in_tube pk (by simpa using B.positive)
    have ep : B.chart (p,0) = (p,p) := by rw [B.forward]; exact Prod.ext rfl (A.zero p pk)
    exact ep ▸ B.chart.map_source src
  have smooth (p) (pk : p∈K) := ((normal_square_laws B hi hs).1 _ (diag p pk)).contDiffAt (B.chart.open_target.mem_nhds (diag p pk))
  have zero : ∀ᶠ y in 𝓝 c, fderiv ℝ (normalSquare B) (y,y) (0,v)=0 := by
    filter_upwards [mem_interior_iff_mem_nhds.mp hc] with y hy
    obtain ⟨inv,der⟩ := actual_diagonal_log_derivative A B hio y hy (hs y (hKI hy)) (hp y (hKI hy)).det_pos.ne'
    have sy : (g y).transpose = g y := by
      ext i j; simpa [Matrix.conjTranspose_apply] using congrFun (congrFun (hp y (hKI hy)).isHermitian i) j
    exact diagonal_gradient_zero B y v inv der sy (smooth y hy)
  rw [mixed_anchor_negative _ c v (smooth c (interior_subset hc)) zero]
  obtain ⟨R,pos,law⟩ := C.positive_hessian
  exact neg_neg_of_pos (law c (interior_subset hc) c (by simpa using pos) v hv).1
#print axioms actual_mixed_anchor_nondegenerate
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC06
