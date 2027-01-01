import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC06FromUniformLog
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open Set Matrix Filter
open scoped Topology ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC06
open GC03 GC04 GC05
variable {m : ℕ} {g : MetricCoeff m} {K I O : Set (Coord m)} {D : GC03Data g K I O}
theorem metricSquare_pos {p v : Coord m} (gp : (g p).PosDef) (hv : v ≠ 0) : 0 < metricSquare g p v := by
  have h := gp.dotProduct_mulVec_pos hv
  simpa only [metricSquare,Matrix.mulVec,dotProduct,Pi.star_apply,star_trivial,Finset.mul_sum,mul_assoc] using h
theorem radial_normal_square (B : GC05Data D) (hi : IsOpen I)
    (hs : ∀ p ∈ I, ∀ i j, ContDiffAt ℝ ∞ (fun y => g y i j) p)
    (p : Coord m) (pk : p ∈ K) (v : Coord m) :
    (fun t : ℝ => normalSquare B (p,normalizedExp D p (D.time/2) (t • v))) =ᶠ[𝓝 0]
      fun t => t^2 * metricSquare g p v := by
  have hz : (p,0) ∈ B.chart.source := B.source_eq ▸ in_tube pk (by simpa using B.positive)
  have c : Continuous (fun t : ℝ => (p,t • v)) := continuous_const.prodMk (continuous_id.smul continuous_const)
  have e : ∀ᶠ t : ℝ in 𝓝 0, (p,t • v) ∈ B.chart.source :=
    c.continuousAt.preimage_mem_nhds (B.chart.open_source.mem_nhds (by simpa using hz))
  filter_upwards [e] with t h
  change normalSquare B (endpointPair D (p,t • v)) = _
  rw [(normal_square_laws B hi hs).2 _ h]
  simp only [metricSquare,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _; ring
#print axioms metricSquare_pos
#print axioms radial_normal_square
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC06
