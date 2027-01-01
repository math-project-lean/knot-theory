import KnotHolonomy.ContractRevision20261109.SourceCoveringActualMonodromy

/-! Propagate a literal fibre surjection along actual path lifting in a
path-connected base. This is used with the original local cap tube map. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology
namespace KnotHolonomy.ContractRevision20261109.SourceCoveringFiberPropagation
open SourceCoveringActualMonodromy
variable {E X A B : Type*} [TopologicalSpace E] [TopologicalSpace X]
  [TopologicalSpace A] [TopologicalSpace B]
variable {p : E → X} {q : A → B} (hp : IsCoveringMap p) (hq : IsCoveringMap q)

include hp hq
theorem actualCoverFiberMap_surjective_of_base [PathConnectedSpace B]
    (F : C(A,E)) (f : C(B,X)) (h : p ∘ F=f ∘ q) (b₀ : B)
    (h₀ : Surjective (actualCoverFiberMap F f h b₀)) (b : B) :
    Surjective (actualCoverFiberMap F f h b) := by
  intro z
  let γ := Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath b₀ b)
  obtain ⟨a,ha⟩ := h₀ (hp.monodromy (γ.map f).symm z)
  refine ⟨hq.monodromy γ a,?_⟩
  rw [←actualCoverFiberMap_monodromy hp hq F f h,ha,
    ←hp.monodromy_trans_apply,Path.Homotopic.Quotient.symm_trans,hp.monodromy_refl]
  rfl

#print axioms actualCoverFiberMap_surjective_of_base
end KnotHolonomy.ContractRevision20261109.SourceCoveringFiberPropagation
