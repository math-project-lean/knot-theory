import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC03ActualNativeRegularDense
noncomputable section
set_option autoImplicit false
open Set Function Topology Filter
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC03

theorem partialChart_dense_preimage {M E : Type*} [TopologicalSpace M] [TopologicalSpace E]
    (e : OpenPartialHomeomorph M E) {S : Set M} (hS : Dense S) :
    Dense {z : E | z ∉ e.target ∨ e.symm z ∈ S} := by
  intro z
  rw [mem_closure_iff]
  intro V hV hz
  by_cases ht : z ∈ e.target
  · let W : Set M := e.source ∩ e ⁻¹' V
    have ho : IsOpen W := by
      rw [isOpen_iff_mem_nhds]
      intro p hp
      exact inter_mem (e.open_source.mem_nhds hp.1)
        ((e.continuousOn.continuousAt (e.open_source.mem_nhds hp.1)).preimage_mem_nhds
          (hV.mem_nhds hp.2))
    have hW : W.Nonempty := by
      refine ⟨e.symm z,e.map_target ht,?_⟩
      change e (e.symm z) ∈ V
      rwa [e.right_inv ht]
    obtain ⟨p,hp,hpS⟩ := hS.inter_open_nonempty W ho hW
    refine ⟨e p,hp.2,Or.inr ?_⟩
    rw [e.left_inv hp.1]
    exact hpS
  · exact ⟨z,hz,Or.inl ht⟩

#print axioms partialChart_dense_preimage
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC03
