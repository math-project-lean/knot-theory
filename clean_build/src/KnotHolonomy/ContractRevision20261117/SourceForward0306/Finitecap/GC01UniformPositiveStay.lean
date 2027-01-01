import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01FiniteFlowBox
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
open Set Function Topology Filter
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01

/-- Joint continuity gives one positive stay-time for every nearby initial
parameter, not just an unrelated time for each parameter. This is the
neighborhood step needed to patch a finite compact-boundary cover. -/
theorem joint_positive_uniform_stay
    {A M : Type*} [TopologicalSpace A] [TopologicalSpace M]
    (F : A × ℝ → M) (S : Set A) (a : A)
    (hF : ContinuousWithinAt F (S ×ˢ Set.Ici 0) (a,0))
    {U : Set M} (hU : IsOpen U) (hbase : F (a,0) ∈ U) :
    ∃ N : Set A, N ∈ nhdsWithin a S ∧ ∃ δ : ℝ, 0 < δ ∧
      ∀ b ∈ N, ∀ t ∈ Set.Ico 0 δ, F (b,t) ∈ U := by
  have h := hF.eventually (hU.mem_nhds hbase)
  rw [nhdsWithin_prod_eq] at h
  obtain ⟨N,hN,V,hV,hNV⟩ := Filter.mem_prod_iff.mp h
  obtain ⟨δ,hδ,hδV⟩ := Metric.mem_nhdsWithin_iff.mp hV
  refine ⟨N,hN,δ,hδ,?_⟩
  intro b hb t ht
  apply hNV
  refine ⟨hb,hδV ⟨?_,ht.1⟩⟩
  change dist t 0 < δ
  rw [Real.dist_eq,sub_zero,abs_of_nonneg ht.1]
  exact ht.2

#print axioms joint_positive_uniform_stay
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
