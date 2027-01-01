import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01ActualBiSmoothCollar
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01BoundedSeamModel
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
open Set Function Topology Filter
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01

def subsetProductHomeomorph {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (S : Set X) (T : Set Y) : ↥(S ×ˢ T) ≃ₜ S × T where
  toFun z := (⟨z.val.1,z.property.1⟩,⟨z.val.2,z.property.2⟩)
  invFun z := ⟨(z.1.val,z.2.val),⟨z.1.property,z.2.property⟩⟩
  left_inv z := by apply Subtype.ext; rfl
  right_inv z := by cases z; rfl
  continuous_toFun :=
    (continuous_subtype_val.fst.subtype_mk _).prodMk (continuous_subtype_val.snd.subtype_mk _)
  continuous_invFun :=
    ((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd)).subtype_mk _

/-- Convert the SAME actual collar map to the product carrier needed by
literal doubled half-products. This only reassociates subtype witnesses. -/
def collarProductHomeomorph {M : Type*} [TopologicalSpace M] (B : Set M) (ε : ℝ)
    (γ : M × ℝ → M)
    (H : ↥(B ×ˢ Set.Ico 0 ε) ≃ₜ ↥(range (fun z : ↥(B ×ˢ Set.Ico 0 ε) => γ z.val))) :
    BoundedHalfProduct B ε ≃ₜ ↥(range (fun z : ↥(B ×ˢ Set.Ico 0 ε) => γ z.val)) :=
  (subsetProductHomeomorph B (Set.Ico 0 ε)).symm.trans H

theorem collarProductHomeomorph_readback {M : Type*} [TopologicalSpace M]
    (B : Set M) (ε : ℝ) (γ : M × ℝ → M)
    (H : ↥(B ×ˢ Set.Ico 0 ε) ≃ₜ ↥(range (fun z : ↥(B ×ˢ Set.Ico 0 ε) => γ z.val)))
    (hH : ∀ z, (H z).val = γ z.val) (z : BoundedHalfProduct B ε) :
    (collarProductHomeomorph B ε γ H z).val = γ (z.1.val,z.2.val) :=
  hH ((subsetProductHomeomorph B (Set.Ico 0 ε)).symm z)

theorem collarProductHomeomorph_boundary {M : Type*} [TopologicalSpace M]
    (B : Set M) (ε : ℝ) (γ : M × ℝ → M)
    (H : ↥(B ×ˢ Set.Ico 0 ε) ≃ₜ ↥(range (fun z : ↥(B ×ˢ Set.Ico 0 ε) => γ z.val)))
    (hH : ∀ z, (H z).val = γ z.val) (hi : ∀ b ∈ B, γ (b,0) = b)
    (r : M → ℝ) (hzero : ∀ b ∈ B, r b = 0)
    (hr : ∀ z, r (H z).val = z.val.2) (z : BoundedHalfProduct B ε) :
    collarProductHomeomorph B ε γ H z ∈
        subsetBoundary B (range (fun w : ↥(B ×ˢ Set.Ico 0 ε) => γ w.val)) ↔
      z ∈ boundedHalfBoundary B ε := by
  constructor
  · intro hz
    have h0 := hzero (collarProductHomeomorph B ε γ H z).val hz
    have ht := hr ((subsetProductHomeomorph B (Set.Ico 0 ε)).symm z)
    exact ht.symm.trans h0
  · intro hz
    change (collarProductHomeomorph B ε γ H z).val ∈ B
    rw [collarProductHomeomorph_readback B ε γ H hH z]
    change z.2.val = 0 at hz
    rw [hz,hi z.1.val z.1.property]
    exact z.1.property

#print axioms subsetProductHomeomorph
#print axioms collarProductHomeomorph_readback
#print axioms collarProductHomeomorph_boundary
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
