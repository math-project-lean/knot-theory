import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01CompactUniformGerm
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
open Set Function Topology Filter
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01

/-- Compact initial parameters yield one actual positive stay-time in any
open neighborhood of their time-zero image. No uniform continuity modulus
or uniform-time assumption is introduced. -/
theorem compact_positive_uniform_stay {A M : Type*} [TopologicalSpace A] [TopologicalSpace M]
    (S : Set A) (hS : IsCompact S) (F : A × ℝ → M) (a : ℝ) (ha : 0 < a)
    (hF : ContinuousOn F (S ×ˢ Set.Ico 0 a))
    (U : Set M) (hU : IsOpen U) (hbase : ∀ b ∈ S, F (b,0) ∈ U) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ a ∧ ∀ b ∈ S, ∀ t ∈ Set.Ico 0 δ, F (b,t) ∈ U := by
  have hloc : ∀ b ∈ S, ∃ N : Set A, N ∈ nhdsWithin b S ∧
      ∃ δ : ℝ, 0 < δ ∧ ∀ c ∈ N ∩ S, ∀ t ∈ Set.Ico 0 δ, F (c,t) ∈ U := by
    intro b hb
    have hc : ContinuousWithinAt F (S ×ˢ Set.Ici 0) (b,0) := by
      have h := hF (b,0) ⟨hb,le_rfl,ha⟩
      change Tendsto F (nhdsWithin (b,0) (S ×ˢ Set.Ico 0 a)) (nhds (F (b,0))) at h
      rw [nhdsWithin_prod_eq,nhdsWithin_Ico_eq_nhdsGE ha,←nhdsWithin_prod_eq] at h
      exact h
    obtain ⟨N,hN,δ,hδ,hstay⟩ := joint_positive_uniform_stay F S b hc hU (hbase b hb)
    exact ⟨N,hN,δ,hδ,fun c hc t ht => hstay c hc.1 t ht⟩
  obtain ⟨δ,hδ,hstay⟩ := compact_uniform_positive_germ S hS (fun b t => F (b,t) ∈ U) hloc
  refine ⟨min δ a,lt_min hδ ha,min_le_right _ _,?_⟩
  intro b hb t ht
  exact hstay b hb t ⟨ht.1,lt_of_lt_of_le ht.2 (min_le_left _ _)⟩

#print axioms compact_positive_uniform_stay
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
