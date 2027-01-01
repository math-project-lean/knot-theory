import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Geometry.Manifold.VectorBundle.Tangent
import Mathlib.Analysis.InnerProductSpace.Basic
noncomputable section
set_option autoImplicit false
open Set Bundle Manifold
open scoped ContDiff Manifold Topology BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC02
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [CompactSpace M] [T2Space M]

/-- The partition is constructed for the specified compact atlas, not supplied as a metric input. -/
theorem exists_finite_chart_partition :
    ∃ (t : Finset M) (w : SmoothPartitionOfUnity t I M univ),
      w.IsSubordinate (fun i : t => (chartAt H i.val).source) := by
  classical
  have hcov : (univ : Set M) ⊆ ⋃ a : M, (chartAt H a).source := fun p _ =>
    mem_iUnion.mpr ⟨p,mem_chart_source H p⟩
  obtain ⟨t,ht⟩ := isCompact_univ.elim_finite_subcover _ (fun a : M => (chartAt H a).open_source) hcov
  refine ⟨t,?_⟩
  apply SmoothPartitionOfUnity.exists_isSubordinate I isClosed_univ (fun i : t => (chartAt H i.val).source) (fun i => (chartAt H i.val).open_source)
  intro p hp
  obtain ⟨a,ha⟩ := mem_iUnion.mp (ht hp)
  obtain ⟨ha,hp⟩ := mem_iUnion.mp ha
  exact mem_iUnion.mpr ⟨⟨a,ha⟩,hp⟩

def finiteChartGram {t : Finset M} (w : SmoothPartitionOfUnity t I M univ)
    (p : M) (u v : TangentSpace I p) : ℝ :=
  ∑ i : t, w i p * inner ℝ
    ((trivializationAt E (TangentSpace I) i.val).continuousLinearMapAt ℝ p u)
    ((trivializationAt E (TangentSpace I) i.val).continuousLinearMapAt ℝ p v)

theorem finiteChartGram_pos {t : Finset M} (w : SmoothPartitionOfUnity t I M univ)
    (hw : w.IsSubordinate (fun i : t => (chartAt H i.val).source))
    (p : M) (v : TangentSpace I p) (hv : v ≠ 0) : 0 < finiteChartGram I w p v v := by
  classical
  obtain ⟨i,hi⟩ := w.exists_pos_of_mem (Set.mem_univ p)
  have hs := hw i (subset_closure (ne_of_gt hi))
  let e := trivializationAt E (TangentSpace I) i.val
  have hb : p ∈ e.baseSet := by simpa only [e,TangentBundle.trivializationAt_baseSet] using hs
  have hn : e.continuousLinearMapAt ℝ p v ≠ 0 := by
    intro h
    apply hv
    have hh := congrArg (e.symmL ℝ p) h
    simpa only [e.symmL_continuousLinearMapAt hb, map_zero] using hh
  apply Finset.sum_pos' (fun j _ => mul_nonneg (w.nonneg j p) real_inner_self_nonneg)
  exact ⟨i,Finset.mem_univ _,mul_pos hi (real_inner_self_pos.mpr hn)⟩

#print axioms exists_finite_chart_partition
#print axioms finiteChartGram_pos
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC02
