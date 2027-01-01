import DG09965DeterminantBounds
noncomputable section
set_option autoImplicit false
open Set MeasureTheory
open scoped ENNReal NNReal BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.DG09965
/-- Finite measurable disjointization eliminates overlap multiplicity.
The local flattening bound applies to ALL subsets, so no mesh-volume
or cardinality supplier is assumed. -/
theorem finite_partition_bound {d : ℕ} {ι:Type*} (t:Finset ι)
    (f:Coord d→Coord d) (V:ι→Set (Coord d)) (hv:∀i,MeasurableSet (V i))
    (m:ℝ≥0) (hb:∀i∈t,∀s⊆V i,volume (f '' s)≤(m:ℝ≥0∞)*volume s)
    (K:Set (Coord d)) (hc:K⊆⋃i∈t,V i) :
    volume (f '' K) ≤ (m:ℝ≥0∞)*volume K := by
  classical
  induction t using Finset.induction_on generalizing K with
  | empty =>
    have he : K=∅ := by simpa using hc
    simp [he]
  | @insert a t hat ih =>
    have hcover : K \ V a ⊆ ⋃i∈t,V i := by
      intro x hx
      obtain ⟨i,hi,hxi⟩ := mem_iUnion₂.mp (hc hx.1)
      rcases Finset.mem_insert.mp hi with rfl | hi
      · exact False.elim (hx.2 hxi)
      · exact mem_iUnion₂.mpr ⟨i,hi,hxi⟩
    have hrest := ih (fun i hi => hb i (Finset.mem_insert_of_mem hi)) (K \ V a) hcover
    have hfirst := hb a (Finset.mem_insert_self a t) (K∩V a) inter_subset_right
    have he : K = (K∩V a) ∪ (K \ V a) := (inter_union_sdiff K (V a)).symm
    calc
      volume (f '' K) = volume ((f '' (K∩V a)) ∪ (f '' (K \ V a))) := by conv_lhs => rw [he, image_union]
      _ ≤ volume (f '' (K∩V a)) + volume (f '' (K \ V a)) := measure_union_le _ _
      _ ≤ (m:ℝ≥0∞)*volume (K∩V a) + (m:ℝ≥0∞)*volume (K \ V a) := add_le_add hfirst hrest
      _ = (m:ℝ≥0∞)*volume K := by rw [←mul_add, measure_inter_add_sdiff K (hv a)]
end KnotHolonomy.ContractRevision20261117.SourceForward0306.DG09965
