import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.DG02ChartedPhaseSmoothEquivalence
noncomputable section
set_option autoImplicit false
open Set Filter Bundle Manifold
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.DG02
open GC02 GC03 GC04 GC05 GC06 GC07
variable {m : ℕ} {E H Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace Y] [ChartedSpace H Y]
    [IsManifold I ∞ Y] [FiniteDimensional ℝ E] [CompactSpace Y] [T2Space Y]
    {G : FibreTensor (M:=Y) I} {F M collar : Set Y} {height : Y → ℝ}
variable (Z : GC07Data I m G F M collar height)
    (sm : ChartSmoothTensorOn I G univ) (sym : ∀ q u v, G q u v = G q v u) (pos : ∀ q v, v ≠ 0 → 0 < G q v v)
include sm sym pos in
theorem chosen_phase_local_smooth_chart (i : F) :
    ∃ L : OpenPartialHomeomorph (Y × Y) (TangentBundle I Y),
      ContMDiffOn (I.prod I) I.tangent ∞ L L.source ∧ ContMDiffOn I.tangent (I.prod I) ∞ L.symm L.target ∧
      ∀ q : diagonalWindow Z, q.val.1 ∈ Z.ball i → q.val.2 ∈ Z.ball i →
        q.val ∈ L.source ∧ L q.val = chosenWindowPhase Z q := by
  obtain ⟨e,D,B,src,law⟩ := everyBall_log_domain Z sm sym pos i
  let T := intrinsicTangentChart e
  let L := ((e.chart.prod e.chart).trans B.chart.symm).trans T.symm
  let Iv := 𝓘(ℝ,Coord m)
  have ep := e.smooth.prodMap e.smooth
  have ei := e.inverse.prodMap e.inverse
  have reg (f : Phase m → Phase m) (U : Set (Phase m)) (ou : IsOpen U) (h : ContDiffOn ℝ ∞ f U) :
      ContMDiffOn (Iv.prod Iv) (Iv.prod Iv) ∞ f U := by
    intro x hx
    apply ContMDiffAt.contMDiffWithinAt
    apply contMDiffAt_iff.mpr
    have c := (h x hx).contDiffAt (ou.mem_nhds hx)
    exact ⟨c.continuousAt,c.contDiffWithinAt⟩
  have binv : ContMDiffOn (Iv.prod Iv) (Iv.prod Iv) ∞ B.chart.symm B.chart.target := reg _ _ B.chart.open_target B.smooth_inverse
  have bexp : ContMDiffOn (Iv.prod Iv) (Iv.prod Iv) ∞ B.chart B.chart.source := by
    apply reg _ _ B.chart.open_source; rw [B.forward]; exact B.smooth_forward
  have ts := intrinsicTangentChart_smooth e
  refine ⟨L,?_,?_,?_⟩
  · exact ts.2.comp ((binv.comp (ep.mono inter_subset_left) inter_subset_right).mono inter_subset_left) inter_subset_right
  · exact (ei.comp (bexp.mono inter_subset_left) inter_subset_right).comp (ts.1.mono inter_subset_left) inter_subset_right
  intro q h0 h1
  obtain ⟨ht,hl⟩ := law q h0 h1
  let w := (e.chart q.val.1,e.chart q.val.2)
  have fst : (B.chart.symm w).1 = e.chart q.val.1 := chart_log_fst B ht
  have hw : (B.chart.symm w).1 ∈ e.chart.target := fst ▸ e.chart.map_source (src h0)
  have base : e.chart.symm (B.chart.symm w).1 = q.val.1 := (congrArg e.chart.symm fst).trans (e.chart.left_inv (src h0))
  refine ⟨⟨⟨⟨src h0,src h1⟩,ht⟩,⟨trivial,hw⟩⟩,?_⟩
  apply Bundle.TotalSpace.ext (x := L q.val) (y := chosenWindowPhase Z q) base
  apply heq_of_eq
  change mfderiv 𝓘(ℝ,Coord m) I e.chart.symm (B.chart.symm w).1 (B.chart.symm w).2 = chosenWindowLog Z q
  rw [fst]; exact hl.symm
#print axioms chosen_phase_local_smooth_chart
end KnotHolonomy.ContractRevision20261117.SourceForward0306.DG02
