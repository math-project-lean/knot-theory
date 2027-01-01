import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01CollarInverseMap
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
open Set Function Topology Filter
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01

theorem collarInverseMap_continuousOn {M : Type*} [TopologicalSpace M]
    (B : Set M) (ε : ℝ) (γ : M × ℝ → M)
    (H : ↥(B ×ˢ Set.Ico 0 ε) ≃ₜ ↥(range (fun z : ↥(B ×ˢ Set.Ico 0 ε) => γ z.val))) :
    ContinuousOn (collarInverseMap B ε γ H)
      (range (fun z : ↥(B ×ˢ Set.Ico 0 ε) => γ z.val)) := by
  rw [continuousOn_iff_continuous_restrict]
  have heq : (fun y : ↥(range (fun z : ↥(B ×ˢ Set.Ico 0 ε) => γ z.val)) =>
      collarInverseMap B ε γ H y.val) = (fun y => (H.symm y).val) := by
    funext y
    simp only [collarInverseMap,dif_pos y.property]
  change Continuous (fun y : ↥(range (fun z : ↥(B ×ˢ Set.Ico 0 ε) => γ z.val)) =>
    collarInverseMap B ε γ H y.val)
  rw [heq]
  exact continuous_subtype_val.comp H.symm.continuous

#print axioms collarInverseMap_continuousOn
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
