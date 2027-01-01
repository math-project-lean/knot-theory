import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01ActualCollarHomeomorph
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
open Set Function Topology Filter
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01

/-- The inverse of the ACTUAL collar homeomorphism, viewed as a native map.
Outside its range it is harmlessly (y,0); no nonempty-carrier assumption or
choice of an unrelated inverse is needed. -/
def collarInverseMap {M : Type*} [TopologicalSpace M] (B : Set M) (ε : ℝ)
    (γ : M × ℝ → M)
    (H : ↥(B ×ˢ Set.Ico 0 ε) ≃ₜ ↥(range (fun z : ↥(B ×ˢ Set.Ico 0 ε) => γ z.val)))
    (y : M) : M × ℝ := by
  classical
  exact if hy : y ∈ range (fun z : ↥(B ×ˢ Set.Ico 0 ε) => γ z.val)
  then (H.symm ⟨y,hy⟩).val else (y,0)

theorem collarInverseMap_apply_image {M : Type*} [TopologicalSpace M]
    (B : Set M) (ε : ℝ) (γ : M × ℝ → M)
    (H : ↥(B ×ˢ Set.Ico 0 ε) ≃ₜ ↥(range (fun z : ↥(B ×ˢ Set.Ico 0 ε) => γ z.val)))
    (hH : ∀ z, (H z).val = γ z.val) (z : M × ℝ) (hz : z ∈ B ×ˢ Set.Ico 0 ε) :
    collarInverseMap B ε γ H (γ z) = z := by
  have hy : γ z ∈ range (fun w : ↥(B ×ˢ Set.Ico 0 ε) => γ w.val) := ⟨⟨z,hz⟩,rfl⟩
  simp only [collarInverseMap,dif_pos hy]
  have he : (⟨γ z,hy⟩ : ↥(range (fun w : ↥(B ×ˢ Set.Ico 0 ε) => γ w.val))) = H ⟨z,hz⟩ :=
    Subtype.ext (hH ⟨z,hz⟩).symm
  rw [he,H.symm_apply_apply]

theorem collarInverseMap_eq_of_image {M : Type*} [TopologicalSpace M]
    (B : Set M) (ε : ℝ) (γ : M × ℝ → M)
    (H : ↥(B ×ˢ Set.Ico 0 ε) ≃ₜ ↥(range (fun z : ↥(B ×ˢ Set.Ico 0 ε) => γ z.val)))
    (hH : ∀ z, (H z).val = γ z.val) (z : M × ℝ) (hz : z ∈ B ×ˢ Set.Ico 0 ε)
    (y : M) (hzy : γ z = y) : collarInverseMap B ε γ H y = z := by
  rw [←hzy]
  exact collarInverseMap_apply_image B ε γ H hH z hz

theorem collarInverseMap_mem_and_right_inverse {M : Type*} [TopologicalSpace M]
    (B : Set M) (ε : ℝ) (γ : M × ℝ → M)
    (H : ↥(B ×ˢ Set.Ico 0 ε) ≃ₜ ↥(range (fun z : ↥(B ×ˢ Set.Ico 0 ε) => γ z.val)))
    (hH : ∀ z, (H z).val = γ z.val) (y : M)
    (hy : y ∈ range (fun z : ↥(B ×ˢ Set.Ico 0 ε) => γ z.val)) :
    collarInverseMap B ε γ H y ∈ B ×ˢ Set.Ico 0 ε ∧ γ (collarInverseMap B ε γ H y) = y := by
  obtain ⟨z,hzy⟩ := hy
  rw [collarInverseMap_eq_of_image B ε γ H hH z.val z.property y hzy]
  exact ⟨z.property,hzy⟩

theorem collarInverseMap_time_readback {M : Type*} [TopologicalSpace M]
    (B : Set M) (ε : ℝ) (γ : M × ℝ → M)
    (H : ↥(B ×ˢ Set.Ico 0 ε) ≃ₜ ↥(range (fun z : ↥(B ×ˢ Set.Ico 0 ε) => γ z.val)))
    (hH : ∀ z, (H z).val = γ z.val) (r : M → ℝ)
    (hr : ∀ z ∈ B ×ˢ Set.Ico 0 ε, r (γ z) = z.2) (y : M)
    (hy : y ∈ range (fun z : ↥(B ×ˢ Set.Ico 0 ε) => γ z.val)) :
    (collarInverseMap B ε γ H y).2 = r y := by
  obtain ⟨hm,he⟩ := collarInverseMap_mem_and_right_inverse B ε γ H hH y hy
  exact (hr _ hm).symm.trans (congrArg r he)

#print axioms collarInverseMap_apply_image
#print axioms collarInverseMap_mem_and_right_inverse
#print axioms collarInverseMap_time_readback
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
