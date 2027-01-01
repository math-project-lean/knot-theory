import DG09965CompactFlatten
import DG09965FinitePartitionBound
noncomputable section
set_option autoImplicit false
open Set MeasureTheory
open scoped ENNReal NNReal
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.DG09965
/-- Actual compact finite Taylor-cover/disjointization estimate. No finite
family/cardinality is confused with a domain cover; no volume-overlap
bound or Sard conclusion is assumed. -/
theorem compact_finite_critical_bound {d:ℕ} (f:Coord d→Coord d)
    (U K:Set (Coord d)) (hU:IsOpen U) (hf:ContDiffOn ℝ 1 f U)
    (hK:IsCompact K) (hKU:K⊆U) (hz:∀x∈K,(fderiv ℝ f x).det=0)
    (m:ℝ≥0) (hm:0<m) : volume (f '' K) ≤ (m:ℝ≥0∞)*volume K := by
  obtain ⟨r,t,hr,hc,hb⟩ := compact_finite_flatten f U K hU hf hK hKU hz m hm
  exact finite_partition_bound t f (fun x:K => Metric.ball x.val (r x))
    (fun _ => Metric.isOpen_ball.measurableSet) m hb K hc
end KnotHolonomy.ContractRevision20261117.SourceForward0306.DG09965
