import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
open Set Function Topology Filter
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01

/-- The SAME original copy inclusion and projection restrict to any actual
interior chart subset. No replacement double carrier is used. -/
def doubleInteriorSubsetHomeomorph {M : Type*} [TopologicalSpace M]
    (B S : Set M) (side : Bool) : S ≃ₜ (inclusion B side '' S) where
  toFun b := ⟨inclusion B side b.val,⟨b.val,b.property,rfl⟩⟩
  invFun w := ⟨projection B w.val,by
    obtain ⟨b,hb,he⟩ := w.property
    rw [← he,projection_inclusion]
    exact hb⟩
  left_inv b := by apply Subtype.ext; rfl
  right_inv w := by
    apply Subtype.ext
    obtain ⟨b,hb,he⟩ := w.property
    change inclusion B side (projection B w.val) = w.val
    rw [← he,projection_inclusion]
  continuous_toFun := ((inclusion_continuous B side).comp continuous_subtype_val).subtype_mk _
  continuous_invFun := ((projection_continuous B).comp continuous_subtype_val).subtype_mk _

#print axioms doubleInteriorSubsetHomeomorph
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
