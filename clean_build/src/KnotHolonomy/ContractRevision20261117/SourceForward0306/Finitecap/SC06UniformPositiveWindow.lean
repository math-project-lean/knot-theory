import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC05ActualSupportQuotient
noncomputable section
set_option autoImplicit false
open Set Filter Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC06
/-- On one actual compact boundary the interval is chosen BEFORE the boundary
point. This turns equality near the whole boundary into one uniform collar
germ. It is not evaluation at a fixed slice. -/
theorem uniform_collar_window {B F : Type*} [TopologicalSpace B] [CompactSpace B] [TopologicalSpace F]
    {ε : ℝ} (hε : 0 < ε) (γ : C(B × ↥(Ico 0 ε), F)) (U : Set F) (hU : IsOpen U)
    (h0 : ∀ b, γ (b,⟨0,le_rfl,hε⟩) ∈ U) :
    ∃ δ : ℝ, 0 < δ ∧ δ < ε ∧ ∀ b, ∀ t : ↥(Ico 0 ε), t.val < δ → γ (b,t) ∈ U := by
  let z : ↥(Ico 0 ε) := ⟨0,le_rfl,hε⟩
  have hp : (univ : Set B) ×ˢ {z} ⊆ γ ⁻¹' U := by
    rintro ⟨b,t⟩ ⟨_,ht⟩
    have hz : t = z := ht
    rw [hz]
    exact h0 b
  obtain ⟨S,W,_,hW,hS,hz,hSW⟩ := generalized_tube_lemma
    isCompact_univ isCompact_singleton (hU.preimage γ.continuous) hp
  obtain ⟨a,ha,hball⟩ := Metric.isOpen_iff.mp hW z (hz (mem_singleton z))
  refine ⟨min (a/2) (ε/2),lt_min (half_pos ha) (half_pos hε),
    lt_of_le_of_lt (min_le_right _ _) (half_lt_self hε),?_⟩
  intro b t ht
  apply hSW
  refine ⟨hS (mem_univ b),hball ?_⟩
  change dist (t.val:ℝ) 0 < a
  rw [Real.dist_eq,sub_zero,abs_of_nonneg t.property.1]
  exact (lt_of_lt_of_le ht (min_le_left _ _)).trans (half_lt_self ha)
#print axioms uniform_collar_window
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC06
