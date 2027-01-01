import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC01NativeLocalD
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold Topology Filter
open scoped ContDiff Manifold Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC01
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
variable (I : ModelWithCorners ℝ E H)

def overlapDomain (p : M) (S : Set M) : Set E :=
  (extChartAt I p).target ∩ (extChartAt I p).symm ⁻¹' S

theorem overlapDomain_mem_nhdsWithin (p : M) {S : Set M} (hS : IsOpen S) {z : E}
    (hz : z ∈ overlapDomain I p S) : overlapDomain I p S ∈ nhdsWithin z (range I) := by
  let e := extChartAt I p
  have hz₁ : z ∈ e.target := hz.1
  have hz₂ : e.symm z ∈ S := hz.2
  have hs : e.symm z ∈ e.source := e.map_target hz₁
  have hm : Filter.map e.symm (nhdsWithin z (range I)) = 𝓝 (e.symm z) := by
    have h := map_extChartAt_symm_nhdsWithin_range' (I := I) hs
    change Filter.map e.symm (nhdsWithin (e (e.symm z)) (range I)) = 𝓝 (e.symm z) at h
    rw [e.right_inv hz₁] at h
    exact h
  have hf : e.symm ⁻¹' S ∈ nhdsWithin z (range I) := by
    change S ∈ Filter.map e.symm (nhdsWithin z (range I))
    rw [hm]
    exact hS.mem_nhds hz₂
  exact inter_mem (extChartAt_target_mem_nhdsWithin_of_mem hz₁) hf

theorem overlapDomain_nhdsWithin (p : M) {S : Set M} (hS : IsOpen S) {z : E}
    (hz : z ∈ overlapDomain I p S) :
    nhdsWithin z (overlapDomain I p S) = nhdsWithin z (range I) := by
  exact le_antisymm (nhdsWithin_mono _ (inter_subset_left.trans (extChartAt_target_subset_range p)))
    (le_inf inf_le_left (le_principal_iff.mpr (overlapDomain_mem_nhdsWithin I p hS hz)))

theorem overlapDomain_unique (p : M) {S : Set M} (hs : IsOpen S) :
    UniqueDiffOn ℝ (overlapDomain I p S) := by
  intro z hz
  rw [uniqueDiffWithinAt_congr (overlapDomain_nhdsWithin I p hs hz)]
  exact I.uniqueDiffOn z (extChartAt_target_subset_range p hz.1)

theorem overlapDomain_closureInterior (p : M) {S : Set M} (hs : IsOpen S) :
    overlapDomain I p S ⊆ closure (interior (overlapDomain I p S)) := by
  intro z hz
  let e := extChartAt I p
  have hp := extChartAt_mem_closure_interior (I := I)
    (show e.symm z ∈ closure (interior S) by rw [hs.interior_eq]; exact subset_closure hz.2)
    (e.map_target hz.1)
  rw [e.right_inv hz.1] at hp
  simpa only [overlapDomain, inter_comm] using hp

#print axioms overlapDomain_unique
#print axioms overlapDomain_closureInterior
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC01
