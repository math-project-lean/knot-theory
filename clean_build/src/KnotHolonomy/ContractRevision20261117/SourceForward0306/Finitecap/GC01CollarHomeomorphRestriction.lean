import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01CollarInverseMap
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
open Set Function Topology Filter
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01

/-- Restrict the SAME actual collar homeomorphism in its time coordinate.
The smaller inverse agrees exactly with the original inverse on its range. -/
theorem restrict_collar_homeomorph {M : Type*} [TopologicalSpace M]
    (B : Set M) (ε δ : ℝ) (hδε : δ ≤ ε) (γ : M × ℝ → M)
    (H : ↥(B ×ˢ Set.Ico 0 ε) ≃ₜ ↥(range (fun z : ↥(B ×ˢ Set.Ico 0 ε) => γ z.val)))
    (hH : ∀ z, (H z).val = γ z.val) :
    ∃ J : ↥(B ×ˢ Set.Ico 0 δ) ≃ₜ ↥(range (fun z : ↥(B ×ˢ Set.Ico 0 δ) => γ z.val)),
      (∀ z, (J z).val = γ z.val) ∧
      EqOn (collarInverseMap B δ γ J) (collarInverseMap B ε γ H) (γ '' (B ×ˢ Set.Ico 0 δ)) := by
  let D := B ×ˢ Set.Ico 0 δ
  let K := B ×ˢ Set.Ico 0 ε
  have hsub : D ⊆ K := fun z hz => ⟨hz.1,hz.2.1,lt_of_lt_of_le hz.2.2 hδε⟩
  have hE : Topology.IsEmbedding (fun z : K => γ z.val) := by
    have h := Topology.IsEmbedding.subtypeVal.comp H.isEmbedding
    change Topology.IsEmbedding (fun z : K => (H z).val) at h
    have heq : (fun z : K => (H z).val) = (fun z => γ z.val) := funext hH
    rw [heq] at h
    exact h
  have hsmall : Topology.IsEmbedding (fun z : D => γ z.val) :=
    hE.comp (Topology.IsEmbedding.inclusion hsub)
  let J := hsmall.toHomeomorph
  have hJ : ∀ z : D, (J z).val = γ z.val := fun _ => rfl
  refine ⟨J,hJ,?_⟩
  rintro y ⟨z,hz,rfl⟩
  rw [collarInverseMap_apply_image B δ γ J hJ z hz,
    collarInverseMap_apply_image B ε γ H hH z (hsub hz)]

/-- The smaller collar range is open by its ORIGINAL scalar time, not by
an assumed open-map theorem. -/
theorem collar_smaller_range_open {M : Type*} [TopologicalSpace M]
    (B : Set M) (ε δ : ℝ) (hδε : δ ≤ ε) (γ : M × ℝ → M) (r : M → ℝ)
    (hcr : Continuous r) (hr : ∀ z ∈ B ×ˢ Set.Ico 0 ε, r (γ z) = z.2)
    (hopen : IsOpen (range (fun z : ↥(B ×ˢ Set.Ico 0 ε) => γ z.val))) :
    IsOpen (range (fun z : ↥(B ×ˢ Set.Ico 0 δ) => γ z.val)) := by
  have heq : range (fun z : ↥(B ×ˢ Set.Ico 0 δ) => γ z.val) =
      range (fun z : ↥(B ×ˢ Set.Ico 0 ε) => γ z.val) ∩ r ⁻¹' Set.Iio δ := by
    ext y
    constructor
    · rintro ⟨z,rfl⟩
      have hz : z.val ∈ B ×ˢ Set.Ico 0 ε :=
        ⟨z.property.1,z.property.2.1,lt_of_lt_of_le z.property.2.2 hδε⟩
      refine ⟨⟨⟨z.val,hz⟩,rfl⟩,?_⟩
      change r (γ z.val) < δ
      rw [hr z.val hz]
      exact z.property.2.2
    · rintro ⟨⟨z,rfl⟩,hzδ⟩
      change r (γ z.val) < δ at hzδ
      rw [hr z.val z.property] at hzδ
      exact ⟨⟨z.val,⟨z.property.1,z.property.2.1,hzδ⟩⟩,rfl⟩
  rw [heq]
  exact hopen.inter (isOpen_Iio.preimage hcr)

#print axioms restrict_collar_homeomorph
#print axioms collar_smaller_range_open
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
