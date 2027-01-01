import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01CompactPositiveStay
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
open Set Function Topology Filter
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01

/-- A compact initial boundary and actual clock turn a neighborhood-containing
finite collar tube into an OPEN half-open collar image after uniform shrinking.
No invariance-of-domain or open-image assumption is used. -/
theorem compact_flow_open_slice {X : Type*} [TopologicalSpace X]
    (S : Set X) (hS : IsCompact S) (γ : X × ℝ → X) (A : ℝ) (hA : 0 < A)
    (hc : ContinuousOn γ (S ×ˢ Set.Ico 0 A)) (hi : ∀ b ∈ S, γ (b,0) = b)
    (r : X → ℝ) (hcr : Continuous r)
    (hr : ∀ b ∈ S, ∀ t ∈ Set.Icc 0 A, r (γ (b,t)) = t)
    (hN : ∀ b ∈ S, γ '' (S ×ˢ Set.Icc 0 A) ∈ nhds b) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ A ∧ IsOpen (γ '' (S ×ˢ Set.Ico 0 δ)) := by
  let U := interior (γ '' (S ×ˢ Set.Icc 0 A))
  have hU : IsOpen U := isOpen_interior
  have hSU : S ⊆ U := fun b hb => mem_interior_iff_mem_nhds.mpr (hN b hb)
  have hbase : ∀ b ∈ S, γ (b,0) ∈ U := by
    intro b hb
    rw [hi b hb]
    exact hSU hb
  obtain ⟨δ,hδ,hδA,hstay⟩ := compact_positive_uniform_stay S hS γ A hA hc U hU hbase
  have heq : γ '' (S ×ˢ Set.Ico 0 δ) = U ∩ r ⁻¹' Set.Iio δ := by
    ext y
    constructor
    · rintro ⟨z,hz,rfl⟩
      refine ⟨hstay z.1 hz.1 z.2 hz.2,?_⟩
      change r (γ z) < δ
      rw [hr z.1 hz.1 z.2 ⟨hz.2.1,(lt_of_lt_of_le hz.2.2 hδA).le⟩]
      exact hz.2.2
    · intro hy
      obtain ⟨z,hz,hzy⟩ := interior_subset hy.1
      refine ⟨z,⟨hz.1,hz.2.1,?_⟩,hzy⟩
      have h := hy.2
      change r y < δ at h
      rw [←hzy,hr z.1 hz.1 z.2 hz.2] at h
      exact h
  refine ⟨δ,hδ,hδA,?_⟩
  rw [heq]
  exact hU.inter (isOpen_Iio.preimage hcr)

#print axioms compact_flow_open_slice
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
